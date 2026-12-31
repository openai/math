module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard

/-! # Pieces of a carrier interaction calculation

Elementary pieces of the cut graph (Beam.2). The piece is indexed at
its vertex; `leg = none` gives the vertex interaction and `leg = some p`
gives the subsequent flight on track `p`, up to the next interaction
or exit. In spacetime each piece has copies for all epochs (`ℤ`), indexed
by the epoch of its vertex.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

inductive Vertex where
  | gate (g : Addr)
  | print (i : Bool)
deriving DecidableEq, Inhabited

def Port.birth (p : Port) : Vertex := .gate p.gate

/-- Piece based at a vertex: interaction (`none`), or leg after the interaction
(on specified track). -/
@[ext]
structure Piece where
  vertex : Vertex
  leg : Option Port
deriving DecidableEq, Inhabited

namespace Board

variable (b : Board)

/-- We use layouts with no self-links, so at most one slot of
each track occurs at each vertex, even forgetting epochs. -/
def NoLoop : Prop := ∀ p, b.IsWire p → (b.dst p).gate ≠ p.gate

def HasVertex : Vertex → Prop
  | .gate g => g ∈ b.gates
  | .print _ => True

def arrival (p : Port) : Option Vertex :=
  match b.dest p with
  | .free => none
  | .print i => some (.print i)
  | .link q _ => some (.gate q.gate)

/-- The tracks through a vertex; arrival epoch is the birth epoch
plus `b.shift p`. -/
def AtVertex (v : Vertex) (p : Port) : Prop :=
  b.HasOut p ∧ (v = p.birth ∨ b.arrival p = some v)

def HasPiece : Piece → Prop
  | ⟨v, none⟩ => b.HasVertex v
  | ⟨v, some p⟩ => b.AtVertex v p

def InPiece (k : Piece) (p : Port) : Prop :=
  b.AtVertex k.vertex p ∧ (k.leg = none ∨ k.leg = some p)

/-- Piece terminating a track. -/
def exits (k : Piece) : Prop :=
  match k.leg with
  | none => False
  | some p => k.vertex ≠ p.birth ∨ b.arrival p = none

/-- Leg along a wire (potentially long; duration can give gain). -/
def Long (k : Piece) : Prop :=
  ∃ p, k = ⟨p.birth, some p⟩ ∧ b.IsWire p

/-- Convert track to gate port (on `AtVertex (.gate g) p`). -/
def localPort (g : Addr) (p : Port) : Port :=
  if g = p.gate then p else b.dst p

/-- Convert gate port to track. -/
def track (p : Port) : Port := by
  classical
  exact if b.HasOut p then p else b.src p

end Board

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
