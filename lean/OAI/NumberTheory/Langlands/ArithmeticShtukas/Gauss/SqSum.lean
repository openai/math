module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room.Independent.AirSum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second moments for the room tensor
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open MeasureTheory

lemma integral_sq_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, z^2 ∂(μ ∗ ν)) =
      ν.real Set.univ * (∫ x, x^2 ∂μ) + μ.real Set.univ * (∫ y, y^2 ∂ν) +
        2*((∫ x, x ∂μ)*(∫ y, y ∂ν)) := by
  have l := (hμ.integrable_sq).comp_fst ν
  have r := (hν.integrable_sq).comp_snd μ
  have b : Integrable (fun z => z.1*z.2) (μ.prod ν) :=
    (hμ.integrable (by norm_num)).mul_prod (hν.integrable (by norm_num))
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x y : ℝ, (x+y)^2=x^2+y^2+2*(x*y) from fun x y => by ring]
  simp only [id_eq] at l r
  have lr : Integrable (fun z => z.1^2+z.2^2) (μ.prod ν) := l.add r
  rw [integral_add lr (b.const_mul _), integral_add l r, integral_const_mul]
  exact congrArg₂ _ (congrArg₂ _ (integral_fun_fst (fun x : ℝ => x^2))
    (integral_fun_snd (fun x : ℝ => x^2)))
    (congrArg _ (integral_prod_mul (fun x => x) (fun x => x)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
