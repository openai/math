module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Quasilinear wave equations with common principal part

The fixed finite-dimensional parameters `p` at each point can encode prescribed
auxiliary/background fields and their derivatives.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise
open Set

/-- Quasilinear wave system. The principal metric may depend on the state `u`,
but not on its derivatives. -/
structure Wave (P E : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dom : Set (P × E)
  g : P × E → Mat 4 4
  F : (P × E) × (Fin 4 → E) → E
  open_dom : IsOpen dom
  smooth_g : ContDiffOn ℝ ∞ g dom
  smooth_F : ContDiffOn ℝ ∞ F (dom ×ˢ univ)
  sliced : ∀ z ∈ dom, Sliced (g z)

namespace Wave

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def metric (W : Wave P E) (p : V 4 → P) (u : V 4 → E) (x : V 4) : Mat 4 4 :=
  W.g (p x, u x)

/-- PDE residual, without normalizing the coefficient of the second time derivative. -/
def resid (W : Wave P E) (p : V 4 → P) (u : V 4 → E) (x : V 4) : E :=
  wavePrincipal (W.metric p u x)⁻¹ u x - W.F ((p x, u x), grad u x)

end Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
