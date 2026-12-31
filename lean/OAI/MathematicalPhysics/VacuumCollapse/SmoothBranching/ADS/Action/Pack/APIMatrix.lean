module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber

/-! # Matrices of real fiber maps -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E F I J : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Classical in
def vector (dom : E ≃ₗ[ℝ] (I → ℝ)) (i : I) : E :=
  dom.symm (Pi.single i 1)

/-- Complexified matrix in the packed bases (for a linear `f`). -/
def matrix (dom : E ≃ₗ[ℝ] (I → ℝ)) (cod : F ≃ₗ[ℝ] (J → ℝ)) (f : E → F) :
    Matrix J I ℂ :=
  .of fun j i => cod (f (vector dom i)) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
