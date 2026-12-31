module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic

set_option autoImplicit false

/-!
Common notation for the Laplacian in `Local` and the closed-background construction.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean Laplacian in three dimensions. -/
def lap (u : X 3 → E) (x : X 3) : E :=
  ∑ i, pd i (pd i u) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic
