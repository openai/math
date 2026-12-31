module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachDeckTests

/-!
# Joint construction: eternal influence

Coordinate descriptions of which points are influenced by the indefinitely
early E corridor. Reference and actual versions use the **same** definitions.
See also `World.Workspace.paint` and `Attach.Reached`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Middle Set Filter
open scoped Topology

/-- Eternal influence set at the last chamber floor, in E labels. -/
def floorSet (ge : Met) : Set (V 3) :=
  {x | ∀ t : ℝ, t < 0 → ∃ p : V 4, p 0 = t ∧
    (Lor.ofSlice ge).Causal eCoords p (tx 0 x)}

/-- Influence set in the closed middle corridor (including the gate). -/
def reach (ge : Met) (B : Middle.Base) (gm : Met) : Set (V 4) :=
  {q | ∃ x ∈ floorSet ge,
    (Lor.ofSlice gm).Causal B.hold (tx 0 (invert x)) q}

/-- Gate trace of the influence, in far labels. In our creased case the label
map `B.Z` does not move. -/
def gate (ge : Met) (B : Middle.Base) (gm : Met) : Set (V 3) :=
  B.Z '' {z | tx 1 z ∈ reach ge B gm}

/-- The calibrated, reference gate influence. -/
def refGate [BaseStation] [Deck] : Set (V 3) :=
  gate BaseStation.e Deck.ref Deck.ref.gm

/-- Actual gate influence in a run. -/
def runGate [Chambers] [Deck] [Mids] (n : ℕ) : Set (V 3) :=
  gate (Chambers.ge n) Deck.ref (Mids.gm n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint
