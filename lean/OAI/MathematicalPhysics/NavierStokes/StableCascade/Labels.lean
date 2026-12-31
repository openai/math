module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype


namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

private lemma nonempty_sigma_fibers {α : Type} {β : α → Type} [Nonempty α] [∀ i, Nonempty (β i)] :
    Nonempty (Sigma β) :=
  ⟨Classical.ofNonempty, Classical.ofNonempty⟩

namespace ResponseSwitch

set_option backward.isDefEq.respectTransparency false in
/-- Two console uses in two different chambers. Each has its own GS bank.
Names reflect calibration order, *not* the packet timeline: late at Minus,
early at Main. -/
inductive Phase
  | late | early
deriving DecidableEq, Fintype

/-- Sizing parameters (at finite scale). -/
structure Dim where
  /-- Delay. -/
  d : ℕ
  /-- Count of pages in **one color** of emitter. -/
  j : ℕ
  /-- Sensors. -/
  y : ℕ
  /-- Actuators. -/
  u : ℕ
  /-- Launch. -/
  z : ℕ
  /-- Both digit depths. -/
  K : ℕ
  /-- Replication. -/
  R : ℕ
  [j_ne : NeZero j]
  [y_ne : NeZero y]
  [u_ne : NeZero u]
  [z_ne : NeZero z]
  [K_ne : NeZero K]
  [R_ne : NeZero R]

namespace Dim

attribute [instance] j_ne y_ne u_ne z_ne K_ne R_ne

variable (m : Dim)

abbrev Y := Fin m.y
abbrev U := Fin m.u
abbrev J := Fin m.j
abbrev Z := Fin m.z
abbrev Depth := Fin m.K
abbrev Lag := Fin (m.d + 1)
abbrev Replica := Fin m.R

/-- Per-entry menu size. -/
def bits := 2 ^ m.K

instance : NeZero m.bits := by unfold bits; infer_instance

abbrev Menu := Fin m.bits

/-- Late matrix inputs, Y lags then U lags. -/
abbrev Ctrl := m.Lag ⊕ m.Lag

/-- Coefficient blocks:
* late: tuner (3), emitter (3), static (one), controller (per input)
* early: bias (`false`), matrix (`true`)
-/
def Block : Phase → Type
  | .late => Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ m.Ctrl
  | .early => Bool

variable (p : Phase)

instance : Fintype (m.Block p) := by cases p <;> dsimp only [Block] <;> infer_instance
instance : Nonempty (m.Block p) := by cases p <;> dsimp only [Block] <;> infer_instance
instance : DecidableEq (m.Block p) := by cases p <;> dsimp only [Block] <;> infer_instance

inductive Width
  | y | u | j | z | one

def width : Width → Type
  | .y => m.Y
  | .u => m.U
  | .j => m.J
  | .z => m.Z
  | .one => Unit

instance (w : Width) : Fintype (m.width w) := by cases w <;> dsimp only [width] <;> infer_instance
instance (w : Width) : Nonempty (m.width w) := by cases w <;> dsimp only [width] <;> infer_instance
instance (w : Width) : DecidableEq (m.width w) := by
  cases w <;> dsimp only [width] <;> infer_instance

variable {m p}

namespace Block

@[match_pattern] def tune (i : Fin 3) : m.Block .late := Sum.inl i
@[match_pattern] def emit (i : Fin 3) : m.Block .late := Sum.inr (.inl i)
@[match_pattern] def static : m.Block .late := Sum.inr (.inr (.inl ()))
@[match_pattern] def ctrl (i : m.Ctrl) : m.Block .late := Sum.inr (.inr (.inr i))
@[match_pattern] def bias : m.Block .early := false
@[match_pattern] def matrix : m.Block .early := true

def dst : {p : Phase} → m.Block p → Width
  | .late, .tune _ => .y
  | .late, .emit _ => .j
  | .late, .static => .u
  | .late, .ctrl _ => .u
  | .early, _ => .z

def src : {p : Phase} → m.Block p → Width
  | .late, .tune _ => .one
  | .late, .emit _ => .one
  | .late, .static => .one
  | .late, .ctrl c => c.elim (fun _ => .y) (fun _ => .u)
  | .early, .bias => .one
  | .early, .matrix => .u

/-- Output address. -/
abbrev A (b : m.Block p) := m.width b.dst
/-- Input address (Unit for vector coefficients). -/
abbrev B (b : m.Block p) := m.width b.src

/-- Matrix-index pair within this block. -/
abbrev Cell (b : m.Block p) := b.A × b.B

end Block

/-- All console coefficients at this phase. -/
abbrev Entry (m : Dim) (p : Phase) := (b : m.Block p) × b.Cell

namespace Entry

@[match_pattern]
def tune (i : Fin 3) (r : m.Y) : m.Entry .late := ⟨.tune i, r, ()⟩

@[match_pattern]
def emit (i : Fin 3) (r : m.J) : m.Entry .late := ⟨.emit i, r, ()⟩

@[match_pattern]
def static (r : m.U) : m.Entry .late := ⟨.static, r, ()⟩

@[match_pattern]
def ctrlY (i : m.Lag) (r : m.U) (s : m.Y) : m.Entry .late := ⟨.ctrl (.inl i), r, s⟩

@[match_pattern]
def ctrlU (i : m.Lag) (r s : m.U) : m.Entry .late := ⟨.ctrl (.inr i), r, s⟩

@[match_pattern]
def bias (r : m.Z) : m.Entry .early := ⟨.bias, r, ()⟩

@[match_pattern]
def matrix (r : m.Z) (s : m.U) : m.Entry .early := ⟨.matrix, r, s⟩

/-- Elimination by coefficient kind (also convenient for constructing
tables). -/
@[elab_as_elim]
def late {motive : m.Entry .late → Sort*}
    (tune : ∀ i r, motive (.tune i r))
    (emit : ∀ i r, motive (.emit i r))
    (static : ∀ r, motive (.static r))
    (ctrlY : ∀ i r s, motive (.ctrlY i r s))
    (ctrlU : ∀ i r s, motive (.ctrlU i r s)) :
    (e : m.Entry .late) → motive e
  | .tune i r => tune i r
  | .emit i r => emit i r
  | .static r => static r
  | .ctrlY i r s => ctrlY i r s
  | .ctrlU i r s => ctrlU i r s

@[elab_as_elim]
def early {motive : m.Entry .early → Sort*}
    (bias : ∀ r, motive (.bias r))
    (matrix : ∀ r s, motive (.matrix r s)) :
    (e : m.Entry .early) → motive e
  | .bias r => bias r
  | .matrix r s => matrix r s

end Entry

variable (m p)

instance : Nonempty (m.Entry p) := nonempty_sigma_fibers

/-- One knob per role in each outer digit switch.
Unit tag x, left or right bool for y/z respectively. -/
abbrev Role := Unit ⊕ Bool ⊕ Bool

/-- Dial index: coefficient, outer digit, role. -/
abbrev Row := m.Entry p × m.Depth × Role

/-- Sheets are paired per inner digit. -/
abbrev Sheet := m.Depth × Bool

/-- Bits for one sheet. -/
abbrev Bits := (m.Row p × m.Replica) → Bool

/-- All bits of this private bank. -/
abbrev Setting := m.Sheet → m.Bits p

/-- Books in this private bank (besides any constant/public book).
Indexed by coefficient block, outer digit, role, sheet.
All pages of one book use the same sheet. -/
def Book := m.Block p × m.Depth × Role × m.Sheet
deriving Fintype, Nonempty, DecidableEq

variable {m p}

namespace Book

def fromKey (b : m.Block p) (k : m.Depth) (r : Role) (s : m.Sheet) : m.Book p :=
  (b, k, r, s)

abbrev block (b : m.Book p) := b.1
abbrev sheet (b : m.Book p) := b.2.2.2

/-- Page address. -/
abbrev Page (b : m.Book p) := b.block.Cell × m.Replica

def row (b : m.Book p) (j : b.Page) : m.Row p :=
  (⟨b.block, j.1⟩, b.2.1, b.2.2.1)

/-- Sign setting at this page. true = +1. -/
def bit (b : m.Book p) (σ : m.Setting p) (j : b.Page) : Bool :=
  σ b.sheet (b.row j, j.2)

end Book
end Dim

/-! ## Memory tape -/

namespace Dim

variable (d : Dim) {K : Type}

/-- Lane index in the queue. Index zero for freshest pair of vectors. -/
abbrev Cell := d.Lag × (d.Y ⊕ d.U)

/-- Inputs to controller, given new measurement and queue readings.
Newest Y-input comes directly, not via the queue; shift past Y-vectors,
dropping the oldest. Use U-readings in full. -/
def head (y : d.Y → K) (q : d.Cell → K) : d.Cell → K
  | (k, .inl r) => Fin.cases (y r) (fun j => q (j.castSucc, .inl r)) k
  | (k, .inr r) => q (k, .inr r)

/-- Queue update, given measurement, control, readings. -/
def shift (y : d.Y → K) (u : d.U → K) (q : d.Cell → K) : d.Cell → K
  | (k, r) => Fin.cases (Sum.elim y u r) (fun j => q (j.castSucc, r)) k

end Dim
end ResponseSwitch

/-! ## Further dimensions -/

/-- Ordinary or spectator station (main chamber). -/
inductive Station
  | ord
  | spec
deriving DecidableEq

namespace MemoryGeometry

/-- Frozen sizes (at one ordinary scale). -/
structure Dim extends ResponseSwitch.Dim where
  /-- Width in bits for each axis of the raw site array. -/
  bitsRaw : Station → ℕ
  /-- Width in bits for each axis of the diffusion session array. -/
  bitsGR : ℕ
  /-- Repetitions in the raw masks. -/
  masks : ℕ

abbrev Cube (w : ℕ) := Fin 3 → Fin (2 ^ w)
abbrev Dim.Raw (d : Dim) (b : Station) := Cube (d.bitsRaw b)
abbrev Dim.GR (d : Dim) := Cube d.bitsGR

end MemoryGeometry

/-- Handle for array dimensions, without other scale or parameter dependencies. -/
class Width where
  table : ℕ → MemoryGeometry.Dim

abbrev Width.panel [Width] (i : ℕ) : ResponseSwitch.Dim :=
  (Width.table i).toDim

/-! ## Cargo slots -/

open ResponseSwitch (Phase)

/-- Kinds of cargo. -/
inductive Crew
  /-- Private digital books. -/
  | bank (p : Phase)
  /-- Public digital (plus and writing payloads). -/
  | data
  /-- Sensor packets. -/
  | mic
  /-- Queue pilots. -/
  | queue
  /-- Signed emitter. Spent on arrival at minus. -/
  | sign
  /-- GR seed singleton. -/
  | seed
  /-- Actuator pilots. -/
  | analog
deriving DecidableEq, Fintype

namespace Crew

@[simp] def Side : Crew → Prop
  | .bank _ | .data | .mic | .queue | .sign => True
  | .seed | .analog => False

@[simp] def Direct : Crew → Prop
  | .bank .early | .data | .seed | .analog => True
  | .bank .late | .mic | .queue | .sign => False

@[simp] def Bit : Crew → Prop
  | .bank _ | .data => True
  | .mic | .queue | .sign | .seed | .analog => False

/-- Which crews arrive in this phase? -/
@[simp] def carries : Phase → Crew → Prop
  | .late => Side
  | .early => Direct

/-- Active entrance demander. -/
@[simp] def busy : Phase → Crew
  | .late => .sign
  | .early => .seed

instance (c : Crew) : Decidable c.Side := by cases c <;> unfold Side <;> infer_instance

instance (c : Crew) : Decidable c.Direct := by
  cases c
  case bank p => cases p <;> unfold Direct <;> infer_instance
  all_goals unfold Direct; infer_instance

instance (c : Crew) : Decidable c.Bit := by cases c <;> unfold Bit <;> infer_instance

instance (p : Phase) (c : Crew) : Decidable (carries p c) := by
  cases p <;> unfold carries <;> infer_instance

@[simp] theorem carries_busy (p : Phase) : carries p (busy p) := by cases p <;> trivial

@[simp] theorem not_bit_busy (p : Phase) : ¬ (busy p).Bit := by cases p <;> simp

@[simp] theorem carries_bank (p : Phase) : carries p (.bank p) := by cases p <;> trivial

@[simp] theorem carries_data (p : Phase) : carries p .data := by cases p <;> trivial

/-- Crew whose scalar reaches the Forge entrance. -/
abbrev Worker (p : Phase) := {c : Crew // carries p c ∧ c ≠ busy p}

/-- Digital crew at the Forge. -/
abbrev Clerk (p : Phase) := {c : Crew // carries p c ∧ c.Bit}

/-- Analog crew at the Forge. -/
abbrev Player (p : Phase) := {c : Crew // carries p c ∧ c ≠ busy p ∧ ¬ c.Bit}

variable {p : Phase}

abbrev Clerk.ofData (p : Phase) : Clerk p := ⟨.data, carries_data p, trivial⟩
abbrev Clerk.ofBank (p : Phase) : Clerk p := ⟨.bank p, carries_bank p, trivial⟩

abbrev Player.mic : Player .late := ⟨.mic, by decide⟩
abbrev Player.queue : Player .late := ⟨.queue, by decide⟩
abbrev Player.analog : Player .early := ⟨.analog, by decide⟩

theorem Bit.ne_busy {c : Crew} (h : c.Bit) (p : Phase) : c ≠ busy p := by
  rintro rfl
  exact not_bit_busy p h

abbrev Clerk.worker (c : Clerk p) : Worker p := ⟨c, c.2.1, c.2.2.ne_busy p⟩
abbrev Player.worker (c : Player p) : Worker p := ⟨c, c.2.1, c.2.2.1⟩

instance : Nonempty (Worker p) := ⟨(Clerk.ofData p).worker⟩
instance : Nonempty (Clerk p) := ⟨.ofData p⟩
instance : Nonempty (Player p) := by cases p; exact ⟨.mic⟩; exact ⟨.analog⟩

end Crew

namespace MemoryGeometry.Dim
open Crew (Worker Clerk Player)
variable (d : MemoryGeometry.Dim)

/-- Paint lanes (one Book per color). -/
abbrev Paint (s : Station) := Fin 3 × d.Raw s

/-- Mask and constant coefficient digits. -/
abbrev Pigment (s : Station) :=
  d.Raw s ⊕ ((Fin 3 × d.Depth) × d.Raw s)

/-- Ordinary matrix digits for affine writing. -/
abbrev Gradient := (Fin 3 × d.Depth) × (d.Raw .ord × d.Z)

/-- Signed slots for a station. -/
abbrev Pocket : Station → Type
  | .ord => d.Pigment .ord ⊕ d.Gradient
  | .spec => d.Pigment .spec

/-- Public bit slots: plus, ordinary, spectator. -/
abbrev Wand := Unit ⊕ (d.Pocket .ord ⊕ d.Pocket .spec)

/-- All slots of a crew. -/
def cell : Crew → Type
  | .bank p => (b : d.Book p) × b.Page
  | .data => d.Wand
  | .mic => d.Y
  | .queue => d.Cell
  | .sign => Fin 3 × d.J
  | .seed => Unit
  | .analog => d.U

instance (s : Station) : Fintype (d.Pocket s) := by
  cases s <;> dsimp only [Pocket] <;> infer_instance

instance (s : Station) : Nonempty (d.Pocket s) := by
  cases s <;> dsimp only [Pocket] <;> infer_instance

instance (c : Crew) : Fintype (d.cell c) := by cases c <;> dsimp only [cell] <;> infer_instance

instance (c : Crew) : Nonempty (d.cell c) := by
  cases c
  case bank p => exact nonempty_sigma_fibers
  all_goals dsimp only [cell]; infer_instance

/-- Slots at the scalar entrance (also, slots at arrival except busy). -/
abbrev Cargo (p : Phase) := (c : Worker p) × d.cell c

/-- All slots arriving here. -/
abbrev Port (p : Phase) := d.cell (Crew.busy p) ⊕ d.Cargo p

/-- Slots furnishing digital commands. -/
abbrev Command (p : Phase) := (c : Clerk p) × d.cell c

/-- Analog slots. -/
abbrev Note (p : Phase) := (c : Player p) × d.cell c

instance (p : Phase) : Nonempty (d.Cargo p) := nonempty_sigma_fibers

instance (p : Phase) : Nonempty (d.Command p) := nonempty_sigma_fibers

instance (p : Phase) : Nonempty (d.Note p) := nonempty_sigma_fibers

/-- Slots at Minus script exit, except signed emitters. -/
abbrev Corn := d.Cargo .late ⊕ d.Port .early

/-- Slots at Minus script exit. -/
abbrev Husk := d.cell .sign ⊕ d.Corn

/-- Slots at Main script exit. -/
abbrev Hand := d.Wand ⊕ d.Z

end MemoryGeometry.Dim

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
