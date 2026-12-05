#!/usr/bin/env python3
"""OptiTransfer - offline PC-to-mobile optical file sender.

No third-party Python packages are required. Uses only Python's standard library.

Protocol v1:
  - 96 x 64 monochrome cells; four asymmetric 6x6 corner finder codes are reserved and tracked by the receiver.
  - The remaining 6,000 cells carry 750 bytes per optical frame.
  - Frame header + payload + CRC32 are padded to exactly 750 bytes.
  - META is sent at the start of every round; END closes every round.
  - One button click displays exactly one optical frame; the frame remains still
    until the user clicks Next Frame. FRAME_INTERVAL_MS sets the minimum hold time.
  - DATA sequence numbers are 1-based. Resend accepts numbers and ranges.
  - FINISH is sent only when the user explicitly chooses Finish Transfer.

The mobile receiver is self-contained in optitransfer_receiver.html.
"""

from __future__ import annotations

import hashlib
import json
import os
import queue
import struct
import threading
import tkinter as tk
import zlib
from pathlib import Path
from tkinter import filedialog, messagebox, ttk

APP_NAME = "OptiTransfer"
VERSION = 1
GRID_COLS = 96
GRID_ROWS = 64
CELL_PIXELS = 8
FRAME_BYTES = 750
CHUNK_SIZE = 700
MAX_FRAME_PAYLOAD = FRAME_BYTES - 36 - 4  # grid bytes - header - CRC32
# Time the current optical frame remains on screen before "Next Frame" is enabled.
# Increase this if the mobile camera needs more time to capture each frame.
# Example: 1000 = 1 second, 1500 = 1.5 seconds, 2000 = 2 seconds.
FRAME_INTERVAL_MS = 2500  # Minimum time each frame stays visible before Next Frame unlocks.
# The mobile receiver continuously scans and confirms each frame; do not advance
# until the phone reports that it accepted the current frame. Increase this to
# 2500-3000 ms for a shaky camera, dim room, or longer camera focus time.
MAX_FILE_SIZE = 1024 * 1024 * 1024  # Keep sender and browser receiver limits consistent.

# > magic, version, type, transfer_id, sequence, total, payload_len,
#   file_size, chunk_size, round_id
HEADER = struct.Struct(">4sBB8sIIHQHH")
MAGIC = b"OTF1"
TYPE_META = 1
TYPE_DATA = 2
TYPE_END = 3
TYPE_FINISH = 4


def is_finder_cell(col: int, row: int) -> bool:
    return (
        (col < 6 and row < 6)
        or (col >= GRID_COLS - 6 and row < 6)
        or (col >= GRID_COLS - 6 and row >= GRID_ROWS - 6)
        or (col < 6 and row >= GRID_ROWS - 6)
    )


FINDER_PATTERNS = (
    ("000000", "010100", "001101", "011000", "000101", "000000"),
    ("000000", "011000", "001010", "010111", "000001", "000000"),
    ("000000", "001011", "011000", "010010", "101000", "000000"),
    ("000000", "000110", "011001", "101000", "010100", "000000"),
)


def finder_bit(col: int, row: int) -> int:
    """Return one of four asymmetric 6x6 finder codes for camera tracking."""
    if col < 6 and row < 6:
        corner, local_col, local_row = 0, col, row
    elif col >= GRID_COLS - 6 and row < 6:
        corner, local_col, local_row = 1, col - (GRID_COLS - 6), row
    elif col >= GRID_COLS - 6 and row >= GRID_ROWS - 6:
        corner, local_col, local_row = 2, col - (GRID_COLS - 6), row - (GRID_ROWS - 6)
    elif col < 6 and row >= GRID_ROWS - 6:
        corner, local_col, local_row = 3, col, row - (GRID_ROWS - 6)
    else:
        raise ValueError("Requested finder bit outside a reserved corner marker")
    return int(FINDER_PATTERNS[corner][local_row][local_col])


def build_frame_bytes(
    frame_type: int,
    transfer_id: bytes,
    sequence: int,
    total_chunks: int,
    file_size: int,
    chunk_size: int,
    round_id: int,
    payload: bytes = b"",
) -> bytes:
    if len(transfer_id) != 8:
        raise ValueError("Transfer ID must be exactly 8 bytes")
    if len(payload) > MAX_FRAME_PAYLOAD:
        raise ValueError(f"Frame payload is too large ({len(payload)} bytes)")
    header = HEADER.pack(
        MAGIC,
        VERSION,
        frame_type,
        transfer_id,
        sequence,
        total_chunks,
        len(payload),
        file_size,
        chunk_size,
        round_id,
    )
    body = header + payload
    encoded = body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)
    if len(encoded) > FRAME_BYTES:
        raise ValueError("Encoded frame exceeds optical frame capacity")
    return encoded.ljust(FRAME_BYTES, b"\x00")


def bytes_to_grid(frame: bytes) -> list[list[int]]:
    if len(frame) != FRAME_BYTES:
        raise ValueError("Optical frame must be exactly 750 bytes")
    grid: list[list[int]] = [[0] * GRID_COLS for _ in range(GRID_ROWS)]
    for row in range(GRID_ROWS):
        for col in range(GRID_COLS):
            if is_finder_cell(col, row):
                grid[row][col] = finder_bit(col, row)

    bit_index = 0
    for row in range(GRID_ROWS):
        for col in range(GRID_COLS):
            if is_finder_cell(col, row):
                continue
            byte_value = frame[bit_index >> 3]
            grid[row][col] = (byte_value >> (7 - (bit_index & 7))) & 1
            bit_index += 1

    if bit_index != FRAME_BYTES * 8:
        raise AssertionError("Optical cell capacity does not match frame size")
    return grid


def grid_to_ppm(grid: list[list[int]], scale: int) -> bytes:
    """Create a binary PPM image using only the standard library."""
    width = GRID_COLS * scale
    height = GRID_ROWS * scale
    header = f"P6\n{width} {height}\n255\n".encode("ascii")
    black = b"\x00\x00\x00" * scale
    white = b"\xff\xff\xff" * scale
    raw = bytearray()
    for row in grid:
        pixel_row = b"".join(white if bit else black for bit in row)
        raw.extend(pixel_row * scale)
    return header + bytes(raw)


class OptiTransferSender:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title(f"{APP_NAME} - Offline Optical Sender")
        self.root.geometry("1280x900")
        self.root.minsize(760, 620)
        self.root.configure(bg="#101418")

        self.source_path: Path | None = None
        self.file_size = 0
        self.total_chunks = 0
        self.file_sha256 = ""
        self.transfer_id = b""
        self.meta_payload = b""
        self.source_signature: tuple[int, int, int] | None = None
        self.hashing = False
        self.hash_queue: queue.Queue = queue.Queue()

        self.round_id = 0
        self.round_sequences = range(0)
        self.round_position = 0
        self.round_phase = "idle"
        self.round_active = False
        self.paused = False
        self.finished = False
        self.after_id: str | None = None
        self.source_handle = None
        self.current_photo = None
        self.current_frame_bytes: bytes | None = None
        self.fullscreen = False
        self.last_frame_caption = "Select a file to begin"

        self._build_ui()
        self.root.protocol("WM_DELETE_WINDOW", self.on_window_close)
        self.root.after(100, self._poll_hash_queue)
        self.root.bind("<Escape>", self._leave_fullscreen)
        self.root.bind("<Configure>", self._on_resize)

    def _build_ui(self) -> None:
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TButton", padding=(10, 7), font=("Arial", 10, "bold"))
        style.configure("TLabel", background="#101418", foreground="#edf2f7", font=("Arial", 10))

        top = tk.Frame(self.root, bg="#101418", padx=12, pady=10)
        top.pack(fill="x")

        title = tk.Label(top, text="OPTITRANSFER", bg="#101418", fg="#7dd3fc",
                         font=("Arial", 17, "bold"))
        title.grid(row=0, column=0, sticky="w", padx=(0, 18))

        self.select_button = ttk.Button(top, text="Select File", command=self.select_file)
        self.select_button.grid(row=0, column=1, padx=4)
        self.start_button = ttk.Button(top, text="Start Transfer", command=self.start_or_advance, state="disabled")
        self.start_button.grid(row=0, column=2, padx=4)
        self.repeat_button = ttk.Button(top, text="Repeat Frame", command=self.repeat_current_frame, state="disabled")
        self.repeat_button.grid(row=0, column=3, padx=4)
        self.fullscreen_button = ttk.Button(top, text="Fullscreen", command=self.toggle_fullscreen)
        self.fullscreen_button.grid(row=0, column=4, padx=4)
        self.finish_button = ttk.Button(top, text="Finish Transfer", command=self.finish_transfer, state="disabled")
        self.finish_button.grid(row=0, column=5, padx=4)

        resend = tk.Frame(self.root, bg="#182129", padx=12, pady=9)
        resend.pack(fill="x", padx=12, pady=(0, 8))
        tk.Label(resend, text="Missing chunks:", bg="#182129", fg="#e2e8f0",
                 font=("Arial", 10, "bold")).pack(side="left")
        self.missing_var = tk.StringVar()
        self.missing_entry = ttk.Entry(resend, textvariable=self.missing_var, width=48)
        self.missing_entry.pack(side="left", padx=8)
        self.resend_button = ttk.Button(resend, text="Resend Selected", command=self.resend_selected, state="disabled")
        self.resend_button.pack(side="left", padx=4)
        tk.Label(resend, text="Examples: 4,6,9-12  |  all  |  check", bg="#182129", fg="#94a3b8",
                 font=("Arial", 9)).pack(side="left", padx=8)

        self.file_label = tk.Label(self.root, text="No file selected", bg="#101418", fg="#cbd5e1",
                                   anchor="w", padx=14, font=("Arial", 9))
        self.file_label.pack(fill="x")
        self.status_label = tk.Label(self.root, text="Ready. Select a file.", bg="#101418", fg="#a7f3d0",
                                     anchor="w", padx=14, pady=5, font=("Arial", 10, "bold"))
        self.status_label.pack(fill="x")

        canvas_wrap = tk.Frame(self.root, bg="#101418", padx=12, pady=8)
        canvas_wrap.pack(fill="both", expand=True)
        self.canvas = tk.Canvas(canvas_wrap, bg="#202a33", highlightthickness=0, cursor="crosshair")
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", self._on_canvas_resize)

        bottom = tk.Label(
            self.root,
            text=(
                "One click displays one frame. Wait until the mobile confirms it was captured, then click Next Frame. "
                "Repeat Frame helps recapture; the mobile scanner continuously retries and tracks small camera movements."
            ),
            bg="#101418", fg="#94a3b8", anchor="w", padx=14, pady=8, font=("Arial", 9)
        )
        bottom.pack(fill="x")
        self._render_idle_message()

    def _set_status(self, text: str, color: str = "#a7f3d0") -> None:
        self.status_label.configure(text=text, fg=color)

    def _render_idle_message(self) -> None:
        self.canvas.delete("all")
        w = max(self.canvas.winfo_width(), 400)
        h = max(self.canvas.winfo_height(), 300)
        self.canvas.create_text(w / 2, h / 2 - 18, text="OPTICAL FRAME", fill="#7dd3fc",
                               font=("Arial", 22, "bold"))
        self.canvas.create_text(w / 2, h / 2 + 20, text=self.last_frame_caption,
                               fill="#e2e8f0", font=("Arial", 12))

    def select_file(self) -> None:
        if self.finished:
            return
        if self.round_active:
            messagebox.showwarning("Transfer in progress", "Wait for the current round to finish before selecting another file.")
            return
        selected = filedialog.askopenfilename(title="Choose a file to transfer")
        if not selected:
            return
        self.source_path = Path(selected)
        self.file_size = 0
        self.total_chunks = 0
        self.file_sha256 = ""
        self.transfer_id = os.urandom(8)
        self.meta_payload = b""
        self.source_signature = None
        self.start_button.configure(state="disabled")
        self.resend_button.configure(state="disabled")
        self.finish_button.configure(state="disabled")
        self.repeat_button.configure(state="disabled")
        self.missing_var.set("")
        self.hashing = True
        self.select_button.configure(state="disabled")
        self.file_label.configure(text=f"Preparing: {self.source_path.name}")
        self._set_status("Calculating SHA-256 and preparing transfer metadata…", "#fcd34d")
        self.last_frame_caption = "Preparing file…"
        self._render_idle_message()
        thread = threading.Thread(target=self._hash_source_worker, args=(self.source_path,), daemon=True)
        thread.start()

    def _hash_source_worker(self, path: Path) -> None:
        try:
            before = path.stat()
            if before.st_size > MAX_FILE_SIZE:
                raise ValueError("This two-file mobile receiver is limited to 1 GiB per file. Choose a smaller file.")
            digest = hashlib.sha256()
            read = 0
            with path.open("rb") as handle:
                while True:
                    block = handle.read(1024 * 1024)
                    if not block:
                        break
                    digest.update(block)
                    read += len(block)
                    self.hash_queue.put(("progress", read, before.st_size))
            after = path.stat()
            if (before.st_size, before.st_mtime_ns, getattr(before, "st_ino", 0)) != (
                after.st_size, after.st_mtime_ns, getattr(after, "st_ino", 0)
            ):
                raise RuntimeError("The source file changed while it was being prepared. Select it again.")
            self.hash_queue.put(("done", str(path), before.st_size, before.st_mtime_ns,
                                 getattr(before, "st_ino", 0), digest.hexdigest()))
        except Exception as exc:  # Report worker errors safely on the Tk thread.
            self.hash_queue.put(("error", str(exc)))

    def _poll_hash_queue(self) -> None:
        try:
            while True:
                item = self.hash_queue.get_nowait()
                if item[0] == "progress":
                    read, size = item[1], item[2]
                    pct = 100 if size == 0 else int(read * 100 / size)
                    self._set_status(f"Preparing file… {pct}%", "#fcd34d")
                elif item[0] == "done":
                    _, path, size, mtime_ns, inode, digest = item
                    self.hashing = False
                    self.select_button.configure(state="normal")
                    self.source_path = Path(path)
                    self.file_size = size
                    self.total_chunks = (size + CHUNK_SIZE - 1) // CHUNK_SIZE
                    if self.total_chunks > 0xFFFFFFFF:
                        raise ValueError("File needs more chunks than this protocol supports.")
                    self.file_sha256 = digest
                    self.source_signature = (size, mtime_ns, inode)
                    self.meta_payload = json.dumps(
                        {
                            "protocol": VERSION,
                            "filename": self.source_path.name,
                            "sha256": digest,
                        },
                        ensure_ascii=False,
                        separators=(",", ":"),
                    ).encode("utf-8")
                    if len(self.meta_payload) > MAX_FRAME_PAYLOAD:
                        raise ValueError("Filename metadata is too large for one optical frame.")
                    self.file_label.configure(
                        text=f"File: {self.source_path.name}  |  Size: {self._format_size(size)}  |  Chunks: {self.total_chunks:,}  |  SHA-256: {digest[:16]}…"
                    )
                    self.start_button.configure(state="normal")
                    self.finish_button.configure(state="normal")
                    self._set_status("File ready. Start the first transfer round.")
                    self.last_frame_caption = "Ready - press Start Transfer"
                    self._render_idle_message()
                elif item[0] == "error":
                    self.hashing = False
                    self.select_button.configure(state="normal")
                    self._set_status("Could not prepare file.", "#fca5a5")
                    messagebox.showerror("File preparation failed", item[1])
                    self.last_frame_caption = "Select a file to retry"
                    self._render_idle_message()
        except queue.Empty:
            pass
        self.root.after(100, self._poll_hash_queue)

    @staticmethod
    def _format_size(size: int) -> str:
        value = float(size)
        for unit in ("B", "KB", "MB", "GB", "TB"):
            if value < 1024 or unit == "TB":
                return f"{value:.1f} {unit}" if unit != "B" else f"{int(value)} B"
            value /= 1024
        return f"{size} B"

    def _source_unchanged(self) -> bool:
        if self.source_path is None or self.source_signature is None:
            return False
        try:
            st = self.source_path.stat()
            current = (st.st_size, st.st_mtime_ns, getattr(st, "st_ino", 0))
            return current == self.source_signature
        except OSError:
            return False

    def start_or_advance(self) -> None:
        """Start a round, then advance exactly one optical frame per click."""
        if self.finished or self.hashing or not self.source_path:
            return
        if self.round_active:
            self._show_next_frame()
            return
        self.start_initial_round()

    def start_initial_round(self) -> None:
        if not self.source_path or self.hashing or self.finished or self.round_active:
            return
        self._begin_round(range(1, self.total_chunks + 1), "Initial transfer")

    def resend_selected(self) -> None:
        if not self.source_path or self.finished or self.round_active:
            return
        raw = self.missing_var.get().strip().lower()
        if not raw:
            messagebox.showinfo("Missing chunks", "Enter chunk numbers/ranges, for example 4,6,9-12, or enter 'all'.")
            return
        try:
            sequences = self._parse_sequence_input(raw)
        except ValueError as exc:
            messagebox.showerror("Invalid chunk list", str(exc))
            return
        self._begin_round(sequences, "Selective retransmission")

    def _parse_sequence_input(self, raw: str) -> list[int] | range:
        if raw == "all":
            return range(1, self.total_chunks + 1)
        if raw in ("check", "end", "meta"):
            # Send only META + END. Useful when the original END frame was missed.
            return []
        parts = raw.replace(";", ",").replace(" ", ",").split(",")
        values: set[int] = set()
        for part in parts:
            part = part.strip()
            if not part:
                continue
            if "-" in part:
                pieces = part.split("-")
                if len(pieces) != 2 or not pieces[0].isdigit() or not pieces[1].isdigit():
                    raise ValueError(f"Invalid range: {part}")
                start, end = int(pieces[0]), int(pieces[1])
                if start > end:
                    raise ValueError(f"Range start is greater than its end: {part}")
                if end - start + 1 > 50000:
                    raise ValueError("A single resend request is limited to 50,000 chunks. Use smaller ranges.")
                values.update(range(start, end + 1))
            else:
                if not part.isdigit():
                    raise ValueError(f"Invalid chunk number: {part}")
                values.add(int(part))
            if len(values) > 50000:
                raise ValueError("A resend round is limited to 50,000 chunks. Split the request into smaller rounds.")
        if not values:
            raise ValueError("No chunk numbers were entered.")
        invalid = [n for n in values if n < 1 or n > self.total_chunks]
        if invalid:
            raise ValueError(f"Chunk numbers must be between 1 and {self.total_chunks:,}. Invalid: {invalid[:10]}")
        return sorted(values)

    def _begin_round(self, sequences, description: str) -> None:
        if not self._source_unchanged():
            messagebox.showerror(
                "Source file changed",
                "The selected file was changed, moved, or replaced after its SHA-256 was calculated. Select the file again before sending."
            )
            return
        if self.round_id >= 0xFFFF:
            messagebox.showerror("Round limit", "The maximum number of transmission rounds has been reached. Start a new transfer.")
            return
        self.round_id += 1
        self.round_sequences = sequences
        self.round_position = 0
        self.round_phase = "meta"
        self.round_active = True
        self.paused = False
        self.start_button.configure(text="Next Frame", state="normal")
        self.repeat_button.configure(state="disabled")
        self.resend_button.configure(state="disabled")
        self.finish_button.configure(state="normal")
        try:
            self.source_handle = self.source_path.open("rb")
        except OSError as exc:
            self.round_active = False
            self.start_button.configure(text="Restart Round", state="normal")
            self.repeat_button.configure(state="disabled")
            self.resend_button.configure(state="normal")
            self._set_status(f"Cannot open source file: {exc}", "#fca5a5")
            return
        count = len(sequences) if not isinstance(sequences, range) else len(sequences)
        self._set_status(
            f"{description} — round {self.round_id}; {count:,} DATA chunk(s). "
            f"Showing one frame per click; dwell time: {FRAME_INTERVAL_MS} ms.",
            "#93c5fd",
        )
        # Show only the first frame (META). The next frame requires another click.
        self._show_next_frame()

    def _get_interval(self) -> int:
        return max(0, int(FRAME_INTERVAL_MS))

    def _enable_next_frame(self) -> None:
        self.after_id = None
        if self.round_active and not self.finished and self.round_phase != "done":
            self.start_button.configure(text="Next Frame", state="normal")
            self._set_status(
                f"{self.last_frame_caption} is ready. Click Next Frame to show the following frame.",
                "#a7f3d0",
            )

    def _show_next_frame(self) -> None:
        if not self.round_active or self.paused or self.finished:
            return
        if self.after_id:
            try:
                self.root.after_cancel(self.after_id)
            except tk.TclError:
                pass
            self.after_id = None
        try:
            if self.round_phase == "meta":
                frame = build_frame_bytes(TYPE_META, self.transfer_id, 0, self.total_chunks,
                                          self.file_size, CHUNK_SIZE, self.round_id, self.meta_payload)
                caption = f"META  |  ROUND {self.round_id}"
                self.round_phase = "data"
            elif self.round_phase == "data":
                if self.round_position >= len(self.round_sequences):
                    # After the final DATA frame, the next click displays END.
                    frame = build_frame_bytes(TYPE_END, self.transfer_id, 0, self.total_chunks,
                                              self.file_size, CHUNK_SIZE, self.round_id, self.meta_payload)
                    caption = f"END OF ROUND {self.round_id}"
                    self.round_phase = "done"
                else:
                    seq = self.round_sequences[self.round_position]
                    if not self._source_unchanged():
                        raise RuntimeError("Source file changed during transfer. Round stopped to avoid a corrupt file.")
                    offset = (seq - 1) * CHUNK_SIZE
                    expected = min(CHUNK_SIZE, self.file_size - offset)
                    self.source_handle.seek(offset)
                    payload = self.source_handle.read(expected)
                    if len(payload) != expected:
                        raise RuntimeError(f"Could not read chunk {seq}; source file may have changed or become unavailable.")
                    frame = build_frame_bytes(TYPE_DATA, self.transfer_id, seq, self.total_chunks,
                                              self.file_size, CHUNK_SIZE, self.round_id, payload)
                    caption = f"DATA  |  CHUNK {seq:,} / {self.total_chunks:,}  |  ROUND {self.round_id}"
                    self.round_position += 1
            elif self.round_phase == "end":
                frame = build_frame_bytes(TYPE_END, self.transfer_id, 0, self.total_chunks,
                                          self.file_size, CHUNK_SIZE, self.round_id, self.meta_payload)
                caption = f"END OF ROUND {self.round_id}"
                self.round_phase = "done"
            elif self.round_phase == "done":
                self._complete_round()
                return
            else:
                return

            self._display_frame(frame, caption)
            self.current_frame_bytes = frame
            self.last_frame_caption = caption
            self.repeat_button.configure(state="normal")
            self.start_button.configure(text="Next Frame", state="disabled")

            dwell_ms = self._get_interval()
            if self.round_phase == "done":
                # Leave END visible for the configured dwell time before completing the round.
                self._set_status(
                    f"{caption}. Keeping END visible for {dwell_ms} ms before completing this round.",
                    "#a7f3d0",
                )
                self.after_id = self.root.after(dwell_ms, self._complete_round)
            else:
                self._set_status(
                    f"{caption}. Keep this frame visible; Next Frame will unlock in {dwell_ms} ms.",
                    "#93c5fd",
                )
                self.after_id = self.root.after(dwell_ms, self._enable_next_frame)
        except Exception as exc:
            self._abort_round(str(exc))

    def repeat_current_frame(self) -> None:
        """Redraw the current frame without advancing the sequence."""
        if not self.round_active or self.finished or self.current_frame_bytes is None:
            return
        try:
            self._display_frame(self.current_frame_bytes, self.last_frame_caption)
            # Restart the dwell period so the mobile camera has another full capture window.
            if self.after_id:
                try:
                    self.root.after_cancel(self.after_id)
                except tk.TclError:
                    pass
                self.after_id = None
            self.start_button.configure(text="Next Frame", state="disabled")
            dwell_ms = self._get_interval()
            if self.round_phase == "done":
                self.after_id = self.root.after(dwell_ms, self._complete_round)
            else:
                self.after_id = self.root.after(dwell_ms, self._enable_next_frame)
            self._set_status(
                f"Repeated {self.last_frame_caption}. Next Frame will unlock in {dwell_ms} ms.",
                "#fcd34d",
            )
        except Exception as exc:
            self._abort_round(str(exc))

    def _complete_round(self) -> None:
        self.after_id = None
        self.round_active = False
        self.paused = False
        if self.source_handle:
            try:
                self.source_handle.close()
            except OSError:
                pass
            self.source_handle = None
        self.start_button.configure(text="Start Transfer", state="disabled")
        self.repeat_button.configure(state="disabled")
        self.resend_button.configure(state="normal")
        self.finish_button.configure(state="normal")
        self._set_status(
            f"Round {self.round_id} complete. Check the mobile receiver for missing chunk numbers, then enter them above to resend.",
            "#a7f3d0",
        )

    def _abort_round(self, reason: str) -> None:
        self.round_active = False
        self.paused = False
        if self.after_id:
            try:
                self.root.after_cancel(self.after_id)
            except tk.TclError:
                pass
            self.after_id = None
        if self.source_handle:
            try:
                self.source_handle.close()
            except OSError:
                pass
            self.source_handle = None
        self.start_button.configure(text="Restart Round", state="normal")
        self.repeat_button.configure(state="disabled")
        self.resend_button.configure(state="normal")
        self._set_status(reason, "#fca5a5")
        messagebox.showerror("Transfer stopped", reason)

    def _display_frame(self, frame: bytes, caption: str) -> None:
        grid = bytes_to_grid(frame)
        canvas_w = max(self.canvas.winfo_width(), 500)
        canvas_h = max(self.canvas.winfo_height(), 350)
        scale = max(4, min(CELL_PIXELS, int(min(canvas_w / GRID_COLS, canvas_h / GRID_ROWS))))
        # Avoid loading a binary PPM through Tk's image decoder. Some macOS
        # Tcl/Tk builds reject this with: "couldn't recognize image data".
        # Build the 1-bit image using Tk's native PhotoImage.put API instead;
        # it is supported by Tk 8.6+ and does not need Pillow or other packages.
        raw_photo = tk.PhotoImage(width=GRID_COLS, height=GRID_ROWS)
        for row_index, row_bits in enumerate(grid):
            row_colors = " ".join("#ffffff" if bit else "#000000" for bit in row_bits)
            raw_photo.put("{" + row_colors + "}", to=(0, row_index))
        photo = raw_photo.zoom(scale, scale)
        self.current_photo = photo
        self.canvas.delete("all")
        x = (canvas_w - GRID_COLS * scale) / 2
        y = (canvas_h - GRID_ROWS * scale) / 2
        self.canvas.create_image(x, y, image=photo, anchor="nw")
        # Bright outline makes the four calibration corners obvious to the receiver.
        self.canvas.create_rectangle(x - 3, y - 3, x + GRID_COLS * scale + 3,
                                     y + GRID_ROWS * scale + 3, outline="#00ffff", width=4)
        self.canvas.create_text(canvas_w / 2, max(18, y - 20), text=caption,
                               fill="#e2e8f0", font=("Arial", 10, "bold"))

    def finish_transfer(self) -> None:
        if not self.source_path or self.finished:
            return
        if not messagebox.askyesno(
            "Finish transfer?",
            "This sends a FINISH optical frame and closes the sender.\n\n"
            "Because there is no return channel, first check the mobile receiver. "
            "If it lists missing chunks, resend them before finishing.\n\nFinish now?"
        ):
            return
        if self.after_id:
            try:
                self.root.after_cancel(self.after_id)
            except tk.TclError:
                pass
            self.after_id = None
        self.round_active = False
        self.paused = False
        if self.source_handle:
            try:
                self.source_handle.close()
            except OSError:
                pass
            self.source_handle = None
        try:
            # A FINISH frame is a final visible signal, not a substitute for END.
            frame = build_frame_bytes(TYPE_FINISH, self.transfer_id, 0, self.total_chunks,
                                      self.file_size, CHUNK_SIZE, max(1, self.round_id), self.meta_payload)
            self._display_frame(frame, "FINISH  |  TRANSFER SESSION CLOSED")
            self.finished = True
            self._set_status("FINISH displayed. The sender will close in 5 seconds.", "#fcd34d")
            for widget in (self.select_button, self.start_button, self.repeat_button,
                           self.resend_button, self.finish_button):
                widget.configure(state="disabled")
            self.root.after(5000, self.root.destroy)
        except Exception as exc:
            messagebox.showerror("Could not finish", str(exc))

    def toggle_fullscreen(self) -> None:
        self.fullscreen = not self.fullscreen
        self.root.attributes("-fullscreen", self.fullscreen)
        self.fullscreen_button.configure(text="Windowed" if self.fullscreen else "Fullscreen")

    def _leave_fullscreen(self, _event=None) -> None:
        if self.fullscreen:
            self.fullscreen = False
            self.root.attributes("-fullscreen", False)
            self.fullscreen_button.configure(text="Fullscreen")

    def _on_resize(self, _event=None) -> None:
        # The image is redrawn only when the canvas itself changes size.
        pass

    def _on_canvas_resize(self, _event=None) -> None:
        if not self.round_active and not self.finished and self.last_frame_caption:
            if self.current_photo is None:
                self._render_idle_message()

    def on_window_close(self) -> None:
        if self.finished:
            self.root.destroy()
            return
        if self.source_path and not self.finished:
            if not messagebox.askyesno(
                "Exit without FINISH?",
                "Closing now will not display the FINISH frame. The receiver may still have a partial transfer. Exit anyway?"
            ):
                return
        if self.after_id:
            try:
                self.root.after_cancel(self.after_id)
            except tk.TclError:
                pass
        if self.source_handle:
            try:
                self.source_handle.close()
            except OSError:
                pass
        self.root.destroy()


def main() -> None:
    root = tk.Tk()
    OptiTransferSender(root)
    root.mainloop()


if __name__ == "__main__":
    main()
