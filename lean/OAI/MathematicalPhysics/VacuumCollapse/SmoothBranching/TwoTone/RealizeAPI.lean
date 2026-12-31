module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicGoal

/-!
# Periodic gas to periodic vacuum

Single-station statistical realization without a cap. The vacuum can
have a longer echo period than its macro input, and the accuracy is
specified with the same local dilation tests as in PRS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

set_option autoImplicit false

public section

open Render Cyl

class RealizeAPI : Prop where
  realize (k m : ℕ) :
    ∃ n : ℕ, ∀ (q : ℕ) (y : Seed) (M : ℝ),
      Plot (gasMode 2) q y → (seedC (gasMode 2) n).mem y →
      Damping.Gentle n y.1 → 2 ≤ M →
      ∃ (p : ℕ) (h : Tensor), 0 < p ∧ q ∣ p ∧ PRS.Vacuum.Goal k m p M y.1 h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone
