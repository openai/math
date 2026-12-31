module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
namespace Hum

open Combinatorics.Langlands

open Ranked
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

lemma sub_le (h : A.Same B) (l l' : S B) (z z' : S h.sum) (x x' : S A) :
    hum h l z x - hum h l' z' x' ≤ h.sum.dim / A.dim * gap z z' +
      B.dim / A.dim * gap l l' + gap x x' := by
  unfold hum
  rw [← mul_sub]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((sub_rk_le_gap ..).trans (gap_sup₂ ..))
    (div_nonneg h.sum.dim_pos.le A.dim_pos.le)) ?_
  apply le_of_eq
  have ha := A.dim_pos
  field_simp
  rw [mul_add, S.gap_sum]
  ring

lemma edge (h : A.Same B) {l l' : S B} {z z' : S h.sum} (hl : l ≤ l') (hz : z ≤ z')
    (x x' : S A) : hum h l z x - hum h l' z' x' ≤ gap x x' := by
  simpa [gap_eq_zero.mpr hl, gap_eq_zero.mpr hz] using sub_le h l l' z z' x x'

lemma gap_dist (x x' : S A) : gap x x' ≤ dist x x' := by
  simpa [S.mass] using BTMetric.gap_le_dist x x'

lemma pad {R : Row C} (h : A.Same B) (p : S R) (l : S B) (z : S h.sum) (x : S A) :
    hum ((Row.Same.refl R).mul h) (S.mul p l)
        (S.act (.mulSum R h) (S.mul p z)) (S.mul p x) =
      hum h l z x + h.sum.dim / A.dim * rk p := by
  unfold hum
  rw [← S.act_mulSum h, ← S.act_sup, S.rk_act, ← S.mul_sup_right, S.rk_mul,
    ← (Row.Iso.mulSum R h).dim_eq, Row.dim_mul, Row.dim_mul,
    mul_div_mul_left _ _ R.dim_ne_zero]
  ring

end Hum
end OAI.NumberTheory.Langlands.ArithmeticShtukas
