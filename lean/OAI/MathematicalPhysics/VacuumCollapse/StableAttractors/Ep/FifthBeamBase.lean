module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork

/-!
# Cells and fields (Beam)

A `Cell` is a spacetime piece: a vertex
interaction or one subsequent leg, considered at a particular epoch.

Fields are computed in each cell; they are envelopes (`Entry`)
indexed by carrier charge. `Page`: actual, comparison and three low
correction fields. We pass trace data for these computations along
edges of the cell graph; each track has a slot in every cell it
visits.

The slots of a cell are labelled locally at its vertex — also on a
leg. Output via a slot goes to a slot (possibly differently labelled)
of a next cell, unless exit. It's an `HTrace` for the destination,
using the destination vertex's profile argument convention (or local
one on exit). See `Scene`, `Graph`, `Core`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Est

open Fifth

/-- A piece indexed also by an epoch. -/
@[ext] structure Cell extends Piece where
  ep : ℤ
deriving Inhabited, DecidableEq

namespace Cell

/-- Interaction cell. -/
def int (v : Vertex) (ep : ℤ) : Cell := ⟨⟨v, none⟩, ep⟩

/-- Interaction cell of a gate. -/
def gate (g : Gate) (ep : ℤ) : Cell := int (.gate g.addr) ep

/-- Interaction cell of a print vertex. -/
def print (i : Bool) (ep : ℤ) : Cell := int (.print i) ep

/-- First leg on a track (possibly the only leg). -/
def flight (p : Port) (ep : ℤ) : Cell := ⟨⟨p.birth, some p⟩, ep⟩

variable (c : Cell)

/-- Associated interaction. -/
def root : Cell := int c.vertex c.ep

def shift (n : ℤ) : Cell := { c with ep := c.ep + n }

variable [Epoch] [Cur]

/-- A valid piece of this graph. -/
def Ok : Prop := board.HasPiece c.toPiece

def zone : Zone :=
  match c.vertex with
  | .gate g => (layout.get g).zone
  | .print i => .send i

/-- Cell is visited by track `p`. -/
def Has (p : Port) : Prop := board.InPiece c.toPiece p

/-- Slot of a track. -/
def slot (p : Port) : Addr := board.slot c.vertex p

/-- Track (output port) occupying a slot. -/
def port (a : Addr) : Port := board.ofSlot c.vertex a

/-- Slot labels in use. All get outputs, including exits. -/
def slots : Finset Addr :=
  match c.leg with
  | none => board.slots c.vertex
  | some p => {c.slot p}

/-- Input slots among these. -/
def inputs : Finset Addr :=
  match c.leg, c.vertex with
  | none, .gate g => (board.node g).ins
  | _, _ => c.slots

/-- Leg cell at slot `a`. -/
def sail (a : Addr) : Cell := { c with leg := some (c.port a) }

/-- Epoch of birth on a track. -/
def birthEp (p : Port) : ℤ :=
  if c.vertex = p.birth then c.ep else c.ep - board.shift p

/-- Exit leg (no destination cell). -/
def Exits : Prop := board.exits c.toPiece

/-- Output epoch, including exits. -/
def outEp : ℤ :=
  match c.leg with
  | some p => if c.vertex = p.birth then c.ep + board.shift p else c.ep
  | none => c.ep

/-- Cell after an output slot (unless exit). -/
def next (a : Addr) : Cell :=
  match c.leg with
  | none => c.sail a
  | some p => int ((board.arrival p).getD default) c.outEp

def nextSlot (a : Addr) : Addr :=
  match c.leg with
  | none => a
  | some p => (c.next a).slot p

/-- Cell before an input slot. -/
def prev (a : Addr) : Cell :=
  match c.leg with
  | none => flight (c.port a) (c.birthEp (c.port a))
  | some _ => c.root

def prevSlot (a : Addr) : Addr :=
  match c.leg with
  | none => (c.port a).label
  | some _ => a

end Cell

/-! ## Solution data -/

/-- Inputs or outputs indexed by slot. -/
abbrev Feed := Addr → HTrace

/-- Circuit-level incoming traces to each interaction. -/
abbrev CutData := Vertex → ℤ → Feed

/-- Computed fields about which we need estimates, plots etc.
Each is represented as a carrier array. The first two have both high
and low parts; remaining fields are purely low. -/
inductive FieldTag
  /-- Actual H, and LF source J (on top of LF+D). -/
  | act
  /-- Comparison Hc, and LF source Jc. -/
  | cmp
  /-- LF correction D. -/
  | bound
  /-- LF driver R. -/
  | driver
  /-- LF remainder R−SR. -/
  | rem
deriving DecidableEq, Inhabited

def FieldTag.lowOnly : FieldTag → Prop
  | .act | .cmp => False
  | _ => True

/-- Complex envelope array, on the germ in question. -/
abbrev Entry := Far.Charge → X 4 → ER.Ten ℂ

/-- Collection of fields. -/
abbrev Page := FieldTag → Entry

def Entry.high (z : Entry) : Entry :=
  fun q => if q = .lf then 0 else z q

def Entry.flip (z : Entry) : Entry :=
  fun q => star (z q.flip)

/-! ## Inputs -/

variable [Epoch]

/-- Admissible harmonic. -/
structure Tone (n : ℋ ℤ) : Prop where
  nonzero : Ev (n ≠ 0)
  tight : tightWord n.natAbs

/-- Good HTrace with *label* cap d and cost c. -/
@[estimate u]
structure Safe (d c : ℝ) (u : ℋ HTrace) : Prop where
  rapid (n : ℋ ℤ) : K.Rapid d c (u n)
  tight (n : ℋ ℤ) (_ : ¬ Tone n) : K.Vanish (u n)

/-- The working cylinder for LF inputs. -/
abbrev lfView : View K (X 4) := .of K (work 55)

/-- Global LF input bound with cap d and cost c.
The basic Beam requirement is `LFGood 0.051 1.001`. -/
abbrev LFGood (d c : ℝ) (f : ℋ LF) : Prop :=
  lfView.Band 0 d (-c) f

/-- Caps in the basic Beam theory. Finer cap statements follow
separately from Twist. -/
def BeamCap (d : ℝ) : Prop := eps0 ≤ d ∧ d ≤ 0.051

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
