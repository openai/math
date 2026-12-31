module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics

/-!
# Round sections in the preferred infinity gauge
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

open Global

/-- Each indicated sphere section of infinity is unit round: admits
a bijection from the unit sphere, C¹ and pulling the metric back to the round one. -/
def RoundCuts (h : X 4 → Mat 4) : Prop :=
  ∀ u : ℝ, u < -1 → ∃ f : X 3 → X 4,
    BijOn f (shell 3) {x | x 0 = 0 ∧ ret x = u} ∧
    ∀ n ∈ shell 3, CAt 1 f n ∧
      ∀ v w : X 3, n ⬝ᵥ v = 0 → n ⬝ᵥ w = 0 →
        (h (f n)).bil (fderiv ℝ f n v) (fderiv ℝ f n w) = v ⬝ᵥ w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
