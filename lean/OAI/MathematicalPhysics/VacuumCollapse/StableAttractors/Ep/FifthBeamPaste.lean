module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTile

/-!
# Pasting the beam computation

Use a partition within cell apertures, and tile over epochs.
On Work30 the partition sums to one where high carriers can be active.
It favors interaction cells in overlaps.

A logbook gives the results on all cells, including exit legs.
If the traces line up, the pasted fields express the global
radiation decomposition. See PasteAPI and Test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth

variable [Epoch]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Cur]

/-- Tile and sum over pieces. -/
def cellSum (u : Cell → X 4 → E) : X 4 → E :=
  tile fun i => ∑ k ∈ board.pieces, u ⟨k, i⟩

/-- Raw cutoff near the center of the cell view. -/
def Cell.window (c : Cell) : X 4 → ℝ :=
  fog {x | ∃ p, c.Has p ∧ c.Aperture p 0.5 x} (K.val ^ (-a))

/-- Partition function. -/
def Cell.part (c : Cell) : X 4 → ℝ :=
  if c.leg = none then c.window else
    c.window * (1 - cellSum (fun d => if d.leg = none then d.window else 0))

def Cell.trim (c : Cell) (u : X 4 → E) : X 4 → E :=
  fun x => c.part x • u x

/-- Global field from one field per cell. -/
def paste (u : Cell → X 4 → E) : X 4 → E :=
  cellSum fun c => c.trim (u c)

def pasteEntry (u : Cell → Entry) : Entry :=
  fun q => paste (fun c => u c q)

end

abbrev Logbook := Cell → Page

def pastePage [Cur] (l : Logbook) : Page :=
  fun r => pasteEntry (fun c => l c r)

/-- Matches across all edges. -/
def Matches (u : ℋ (Cell → Entry)) : Prop :=
  ∀ (c d : ℋ Cell) (i j : ℋ Addr), Ev (c.Edge i d j) →
    K.TrSimilar (c.give (u c) i) (d.take (u d) j)

/-- Matches at cuts downstream of a sender cell (edge from such a cell). -/
def MatchesSend (u : ℋ (Cell → Entry)) : Prop :=
  ∀ (c d : ℋ Cell) (i j : ℋ Addr), Ev (c.Edge i d j) →
    Ev (∃ k, c.zone = .send k) →
    K.TrSimilar (c.give (u c) i) (d.take (u d) j)

def Cell.Computed (c : ℋ Cell) (e : ℝ) (f : ℋ LF) (z : ℋ Page) : Prop :=
  ∃ u v : ℋ Feed, disk c e u ∧ disk c e v ∧ Ev (z = c.solve f u v)

/-- Computed fields with sender matching. -/
structure Logged (e : ℝ) (f : ℋ LF) (l : ℋ Logbook) : Prop where
  lf : BeamLF e f
  at_cell (c : ℋ Cell) (_ : Ev c.Ok) : Cell.Computed c e f (l c)
  act : MatchesSend (fun c => l c .act)
  cmp : MatchesSend (fun c => l c .cmp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
