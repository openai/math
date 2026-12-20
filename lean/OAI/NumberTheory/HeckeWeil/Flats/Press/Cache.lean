module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Protocol

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Local pattern info for a box. -/
@[oom_inline] abbrev Map := Layout t.g t.k f.D × (Bool → Routes t.g t.k f.D t.D)

/-- Pre-transaction data at a box. -/
@[oom_inline] abbrev Pack := t.Map × (Vec t.k → f.Code)

/-- Box data: local pattern info, old gate codes for whole pack, ticket. -/
@[oom_inline] abbrev Cache := t.Pack × t.Ticket

/-- Data gathered at a cell: mode and pulled site-box data. -/
@[oom_inline] abbrev Tray := Bool × (t.g.C → t.g.S × t.Cache)

/-- Cell description adding digit. -/
@[oom_inline] abbrev Payload := t.Tray × Digit c

/-- Box data from pattern, by box base. -/
def map (p : t.Pat) (b : t.Boxes) : t.Map :=
  (p.layout b, fun m => (p.plan m).routes b)

/-- Collect site-box data. -/
def tray (p : t.Pat) (m : Bool) (data : t.Box → t.Cache) (w : t.Cell) : t.Tray :=
  (m, fun a =>
    let r := (p.plan m).pullNode (w, a)
    (r.2, data r.1))

variable {t : Turn f}

/-- Local tile decoding. -/
def tile (s : Stock f) (v : t.Pack) : Tile t.g t.k f.D f.J :=
  ⟨v.1.1, s.decode ∘ v.2⟩

/-- Local node decoding. -/
def node (P : t.Protocol) (s : Stock f) (m : Bool) (v : t.g.S × t.Cache) :
    Node t.g t.k f.D t.D f.J :=
  let a := tile s v.2.1
  ⟨a, (P.seller a).sheet v.2.2, v.2.1.1.2 m, v.1⟩

/-- Local decoding of next gate from cell description. -/
def gate (P : t.Protocol) (s : Stock f) (v : t.Payload) : Gate t.D t.Slots :=
  let b : Batch t.g t.k f.D t.D f.J := ⟨node P s v.1.1 ∘ v.1.2⟩
  b.gate.digit v.2

/-- File allocation and codec. -/
structure Memory (P : t.Protocol) (s : Stock f) where
  n : ℕ
  room : n + 3 ≤ c.p
  box : Placement c t.Boxes
  box_at : box.start = floorAt c n
  cell : Stock t.next
  cell_at : cell.p.start = floorAt c (n + 1)
  save : t.Cache ↪ Word c
  write : t.Payload ↪ Word c
  law (v) : cell.gate (write v) = gate P s v

/-- Can set this up: cell description fits increased gate-code budget. -/
lemma memory (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ m : Memory P s, m.n = n := by
  obtain ⟨b, hb⟩ := place (c := c) (B := t.Boxes) n (by omega) (by oom)
  obtain ⟨save⟩ := file_encode (c := c) (A := t.Cache) (short_of_width _ _ (by oom))
  have short : width t.Payload ≤ t.next.codeBits := by
    conv_rhs => rw [Format.codeBits, t.progress_next]
    oom
  obtain ⟨cell, w, hc, law⟩ :=
    Stock.create t.next (n + 1) (by omega) (gate P s) (short_of_width _ _ short)
  exact ⟨⟨n, room, b, hb, cell, hc, save, w, law⟩, rfl⟩

variable (t : Turn f)

/-- Box private metadata. -/
@[oom_inline] abbrev BoxFile := t.Box → Word c

/-- Cell private metadata. -/
@[oom_inline] abbrev CellFile := t.Cell → Word c

/-- Private guesses for layer. -/
@[oom_inline] abbrev Secret := t.BoxFile × t.CellFile

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Lane allocation for both files. -/
def o : Offset c t.Y := m.cell.o

/-- Tape for box file. -/
def saved := m.box.tape m.o

lemma first : m.saved.Before (floorAt c (m.n + 1)) := by
  rw [floorAt, add_mul, one_mul, ← floorAt, ← m.box_at]
  exact m.box.before m.o

lemma second : m.cell.tape.After (floorAt c (m.n + 1)) := by
  rw [← m.cell_at]
  exact m.cell.p.after m.cell.o

/-- On scratch. -/
def tape : Tape c t.Secret :=
  m.saved.join m.cell.tape m.first m.second

lemma before : m.tape.Before (floorAt c (m.n + 3)) := by
  apply Tape.before_join
  · unfold floorAt; gcongr; omega
  · intro i
    apply (m.cell.p.before m.cell.o i).trans_le
    rw [m.cell_at]
    simp only [floorAt, add_mul]
    omega

lemma after : m.tape.After (floorAt c m.n) := by
  rintro (i | i)
  · rw [← m.box_at]; exact m.box.after m.o i
  · exact le_trans (by unfold floorAt; gcongr; omega) (m.second i)

/-- Read ticket field. -/
def ticket := field m.save ⟨fun _ => 0, default, 0, 0⟩

/-- Read digit field. -/
def digit := field m.write ⟨0, by oom⟩

/-- Ticket vector from file. -/
def tickets (b : t.BoxFile) := m.ticket ∘ b

/-- Digit vector from file. -/
def digits (b : t.CellFile) := m.digit ∘ b

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

/-- Intended pre-transaction box data. -/
def pack (b : t.Box) : t.Pack :=
  (t.map x.net b.1, fun k => s.short (x.b (b.1.1, (t.mix x.i).get (b.2, k))))

/-- Intended cache given tickets. -/
def cache (z : t.Tickets) (b : t.Box) : t.Cache := (x.pack b, z b)

/-- Intended cell data before adding digit. -/
def tray (z : t.Tickets) := t.tray x.net (x.mode z) (x.cache z)

/-- Canonical box writing. -/
def boxes (z : t.Tickets) : t.BoxFile := m.save ∘ x.cache z

/-- Canonical cell writing. -/
def cells (z : t.Tickets) (j : t.Digits) : t.CellFile :=
  fun w => m.write (x.tray z w, j w)

lemma tickets (z) : m.tickets (x.boxes m z) = z := funext fun b =>
  field_write _ _ (x.pack b) (z b)

lemma digits_read (z j) : m.digits (x.cells m z j) = j := funext fun w =>
  field_write _ _ (x.tray z w) (j w)

/-- Decodes to intended gate. -/
lemma gate_next (z j w) :
    m.cell.gate (x.cells m z j w) = ((x.swap z).raw.digit j).gate w :=
  m.law (x.tray z w, j w)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
