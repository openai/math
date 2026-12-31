module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleGeneric
import OAI.NumberTheory.Langlands.PosReal.ScaleEReal
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! # Level budgets after resizing -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith Selection ProbabilityTheory
variable {R : Arith} (c : PosReal)

lemma Arith.Bundle.d_scale (A : R.Bundle) (X : A.Cut) :
    (A.scale c).d X = (c.val : EReal) * A.d X := by
  let e : EReal ≃o EReal :=
    { toFun := ((c.val : EReal) * ·)
      invFun := (((c.val⁻¹ : ℝ) : EReal) * ·)
      left_inv x := by dsimp; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ c.prop.ne']; simp
      right_inv x := by dsimp; rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ c.prop.ne']; simp
      map_rel_iff' := c.scale_le }
  change _ = e _
  simp only [d, map_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => EReal.coe_mul ..

lemma Arith.Bundle.Neutral.scale {A : R.Bundle} (h : A.Neutral) :
    (A.scale c).Neutral where
  deg := by rw [scale_deg,h.deg,mul_zero]
  nonpos X := by
    erw [d_scale]
    simpa using (c.scale_le.mpr (h.nonpos X))

lemma pdf_scaled (s d : ℝ) :
    gaussianPDFReal 0 ((c.val*d) ^ 2).toNNReal s =
      gaussianPDFReal 0 (d ^ 2).toNNReal (s/c) / c := by
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _), sub_zero]
  rw [mul_pow, mul_left_comm _ (c.val^2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.prop.le]
  simp only [div_eq_mul_inv,mul_inv,mul_pow,inv_pow]
  ring_nf

lemma Selection.LevelBudget.scale [Coherent R] [Coherent (R.scale c)]
    {A : Row R.B} {x : R.generic A} {H} (h : LevelBudget x H) :
    LevelBudget (R := R.scale c) (R.genericResize c x) (c.val^2 * H) := by
  have hz : dist (R.genericResize c x) 0 = c.val * dist x 0 := by
    simpa only [show R.genericResize c (0 : R.generic A) = 0 from (R.genericResize c).map_center A]
      using (R.genericResize c).dist_eq x 0
  intro s
  rw [genericResize_toScore, hz,pdf_scaled]
  have alg (a : ℝ) : a / c * (c.val^2 * H) = c.val * (a * H) := by
    have := c.prop
    field_simp
  rw [alg,EReal.coe_mul]
  change -(A.bdl.scale c).d (((A.toScore x).scale c).ge s) ≤ _
  erw [Bundle.d_scale, Score.ge_scale _ c.prop, ← mul_neg]
  exact c.scale_le.mpr (h (s/c))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
