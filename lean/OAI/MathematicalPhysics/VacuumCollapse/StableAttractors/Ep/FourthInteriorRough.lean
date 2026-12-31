module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRoughDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLowInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Rough a priori estimate (EInvert)

The all-axis a priori estimates, in powers, with control only
through a given time. Use the parametrices of Interior.LowInverse
and the inversion machinery of Interior.Solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

open Fourth.I -- internal

/-- Rough estimate, linearized reduced operator on the working cylinder. -/
theorem roughRed :
    Usually (∃ A : ℝ, ∀ γ : ℋ ℝ, Weight γ → Ev (A ≤ γ) →
      RoughEstimate γ (law.linF gStar)) := /-impl-/ by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    obtain ⟨A, h⟩ := demand% ready_rough
    exact ⟨A, fun γ w l => rough_red (h .red rfl γ ⟨w, fun _ => l⟩)⟩

/-- Rough estimate, auxiliary constraint wave. -/
theorem roughC :
    Usually (∀ γ : ℋ ℝ, Weight γ → RoughEstimate γ (law.cF gStar)) := /-impl-/ by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    obtain ⟨_, h⟩ := demand% ready_rough
    exact fun γ w => rough_c (h .c rfl γ ⟨w, by rintro ⟨⟩⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
