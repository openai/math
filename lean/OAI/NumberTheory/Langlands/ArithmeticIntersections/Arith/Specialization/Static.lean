module
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TanRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Static: cylinder gap through a window
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
open scoped Ac
open MeasureTheory

variable {R : Arith} {v : R.Place}
variable (s : Specialization v) [s.Good] (a b : ℝ) (A B : R.Bundle)

private theorem integral_gap (X : R.C) (p q : Sb (v.reduce a b X)) :
    gap p q = v.weight * ∫ e : v.Eval, e.gap p q ∂v.law := by
  simp only [Place.Eval.gap, integral_sub (v.integrable_len _) (v.integrable_len _),
    mul_sub]
  have h := v.isLocal_reduce a b X
  rw [v.integral_len (h.of_monic (Sb.incl_monic _)), v.integral_len (h.of_monic (Sb.incl_monic _))]
  simp only [Place.len, mul_div_cancel₀ _ v.weight_pos.ne']
  rfl

variable [SpCylAPI]
omit [SpCylAPI] in
private theorem sp_box (P : A.Cut) (u : B.Cut) :
    s.sp a b (A.tensor B) (P.boxPlus u) =
      v.lft a b A B (s.sp a b A P) ⊔ v.rgt a b A B (s.sp a b B u) := sp_union ..

theorem box_mono {P P' : A.Cut} (h : s.sp a b A P ≤ s.sp a b A P') (u : B.Cut) :
    s.sp a b (A.tensor B) (P.boxPlus u) ≤ s.sp a b (A.tensor B) (P'.boxPlus u) := by
  simp only [sp_box]
  exact sup_le_sup ((SpCylAPI.family s a b B A).right.row_mono h) le_rfl

theorem gap_box (P : A.Cut) (u w : B.Cut) :
    gap (s.sp a b (A.tensor B) (P.boxPlus u)) (s.sp a b (A.tensor B) (P.boxPlus w)) =
      (A.rank - Ranked.rk P) * gap (s.sp a b B u) (s.sp a b B w) := by
  rw [integral_gap, integral_gap, mul_left_comm (A.rank - _) v.weight, ← integral_const_mul (A.rank - _)]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun e => ?_
  simp only [sp_box]
  exact (SpCylAPI.family s a b A B).left.gap_sup ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
