module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integral against the reciprocal cone weight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open MeasureTheory Set

variable {a : ℝ}

private theorem pos : EqOn (fun x => exp (-cone a x)) (fun x => exp (-a * x)) (Ioi 0) := by
  intro x hx
  simp [cone, abs_of_pos (show 0 < x from hx)]

private theorem neg : EqOn (fun x => exp (-cone a x)) (fun x => exp (a * x)) (Iic 0) := by
  intro x hx
  simp [cone, abs_of_nonpos (show x ≤ 0 from hx)]

theorem integrable_cone (ha : 0 < a) : Integrable (fun x => exp (-cone a x)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · exact (integrableOn_exp_mul_Iic ha 0).congr_fun neg.symm measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun pos.symm measurableSet_Ioi

theorem integral_cone (ha : 0 < a) : ∫ x, exp (-cone a x) = 2 / a := by
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (integrable_cone ha), compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi pos, setIntegral_congr_fun measurableSet_Iic neg,
    integral_exp_mul_Ioi (neg_neg_of_pos ha), integral_exp_mul_Iic ha]
  simp
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
