module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-! # Casting real-valued fields to complex -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Commutes even at nondifferentiable points: nondifferentiability persists after casting. -/
theorem pd_ofReal {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (i : ι) (f : E → ℝ) :
    pd i (fun x => (f x : ℂ)) = fun x => ((pd i f x : ℝ) : ℂ) := /-impl-/ by
  funext x
  by_cases h : DifferentiableAt ℝ f x
  · exact pd_clm i Complex.ofRealCLM h
  · have g : ¬ DifferentiableAt ℝ (fun x => (f x : ℂ)) x :=
      fun g => h (Complex.reCLM.differentiableAt.comp x g)
    simp [pd, fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt g]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
