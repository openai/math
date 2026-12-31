module

public import OAI.NumberTheory.Langlands.ArchBasic
public import OAI.NumberTheory.Langlands.ExplicitDigamma

/-!
# Archimedean distribution on exponentials
-/

public section

namespace OAI.NumberTheory.Langlands

open Complex

variable {μ z : ℂ}

lemma archIntegrand_exp (μ z : ℂ) :
    archIntegrand μ (fun x ↦ exp (z*x)) =
      fun x ↦ archKernel (1/2+μ-z) x - archKernel 1 x := by
  ext x : 1
  rw [archIntegrand_eq, ofReal_zero, mul_zero, exp_zero, mul_one, sub_eq_add_neg _ z,
    ← archKernel_mul_exp _ (-z), neg_neg]

lemma archIntegrable_exp (hz : 0 < (1/2+μ-z).re) :
    ArchIntegrable μ (fun x ↦ exp (z*x)) := by
  rw [ArchIntegrable, archIntegrand_exp]
  exact integrable_archKernel_sub hz (by simp)

lemma archDist_exp (hz : 0 < (1/2+μ-z).re) :
    archDist μ (fun x ↦ exp (z*x)) = -digammaℝ (1/2+μ-z) := by
  rw [archDist, ofReal_zero, mul_zero, exp_zero, mul_one, archIntegrand_exp,
    ← digammaℝ_sub_eq_integral_archKernel (by simp) hz]
  ring

end OAI.NumberTheory.Langlands
