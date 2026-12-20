module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Grading excess

Control squared distance to two-block sums using grading/projection.
For an upper bound we exploit monotonicity of the excess in each block.
This gives in particular an exact inequality for axis points.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.WOps

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K}
  {C : Catalog S} [CharZero K] [a.Air]
  (W : WOps a C) [WCore W]
  {R : Rack C} {A B : Row I} (h : Row.Match a.U A B)

local notation "p" => Row.prop a.U A B
local notation "q" => Row.prop a.U B A

@[expose] def gradeError (z : W R (A+B)) (x : W R A) (y : W R B) :=
  dist z (W.sum h x y) ^ 2 - p * dist (W.pr h z) x ^ 2 - q * dist (W.res h z) y ^ 2

lemma gradeError_eq (z : W R (A+B)) (x : W R A) (y : W R B) :
    W.gradeError h z x y = dist z (W.sum h x y)^2 -
      dist (W.sum h (W.pr h z) (W.res h z)) (W.sum h x y)^2 := by
  rw [gradeError, WCore.dist_sq_sum]
  ring

private lemma dist_sum_l1 (x x' : W R A) (y y' : W R B) :
    dist (W.sum h x y) (W.sum h x' y') ≤ dist x x' + dist y y' := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WCore.dist_sq_sum]
  exact (add_le_add (mul_le_of_le_one_left (sq_nonneg _) h.prop_lt_one.le)
    (mul_le_of_le_one_left (sq_nonneg _) h.symm.prop_lt_one.le)).trans (by
      linarith only [mul_nonneg (dist_nonneg (x := x) (y := x')) (dist_nonneg (x := y) (y := y'))])

lemma axis_expand (z : W R (A+B)) (t : ℝ) :
    dist z (W.sum h (shift 0 (-t)) 0)^2 =
    p * t^2 + 2 * p * t * len (W.pr h z) +
    (p * dist (W.pr h z) 0 ^ 2 + q * dist (W.res h z) 0 ^ 2) +
    W.gradeError h z (shift 0 (-t)) 0 := by
  rw [gradeError, dist_sq_shift_right, len_zero, WAlgebra.rate_one]
  ring

lemma gradeError_nonneg (z : W R (A+B)) (x : W R A) (y : W R B) :
    0 ≤ W.gradeError h z x y := by
  have g := WCore.dist_sq_grade h z (W.sum h x y)
  rw [W.pr_sum, W.res_sum] at g
  rw [gradeError, sub_sub]
  exact sub_nonneg.mpr g

lemma gradeError_zero (z : W R (A+B)) :
    W.gradeError h z 0 0 ≤ dist z 0 ^ 2 := by
  rw [gradeError_eq, W.sum_zero]
  exact sub_le_self _ (sq_nonneg _)

/-- Excess increases with the first coordinate. -/
lemma gradeError_mono (z : W R (A+B)) {x x' : W R A} (hx : x ≤ x') (y : W R B) :
    W.gradeError h z x y ≤ W.gradeError h z x' y := by
  have c := cross_nonneg (W.le_sum_pr h z) (W.sum_mono h hx (le_refl y))
  rw [cross, WCore.dist_sq_sum, WCore.dist_sq_sum] at c
  unfold gradeError
  linear_combination 2 * c

/-- Excess decreases with the second coordinate. -/
lemma gradeError_anti (z : W R (A+B)) (x : W R A) {y y' : W R B} (hy : y ≤ y') :
    W.gradeError h z x y' ≤ W.gradeError h z x y := by
  have c := cross_nonneg (W.sum_res_le h z) (W.sum_mono h (le_refl x) hy)
  rw [cross, WCore.dist_sq_sum, WCore.dist_sq_sum] at c
  unfold gradeError
  linear_combination 2 * c

lemma axis_lower (z : W R (A+B)) (t : ℝ) :
    p * t^2 + 2 * p * t * len (W.pr h z) ≤ dist z (W.sum h (shift 0 (-t)) 0)^2 := by
  rw [axis_expand]
  exact le_trans (le_add_of_nonneg_right
    (add_nonneg (mul_nonneg (Row.prop_pos ..).le (sq_nonneg _))
      (mul_nonneg (Row.prop_pos ..).le (sq_nonneg _))))
    (le_add_of_nonneg_right (W.gradeError_nonneg ..))

lemma axis_upper (z : W R (A+B)) {t : ℝ} (ht : 0 ≤ t) :
    dist z (W.sum h (shift 0 (-t)) 0)^2 ≤
      p * t^2 + 2 * p * t * len (W.pr h z) + dist z 0^2 := by
  rw [axis_expand]
  have ha : shift (0 : W R A) (-t) ≤ 0 := by
    simpa using W.monotone_shift_alg (0 : W R A) (neg_nonpos.mpr ht)
  refine (add_le_add (le_refl _) (W.gradeError_mono h z ha _)).trans_eq ?_
  rw [gradeError, W.sum_zero]
  ring

lemma gradeError_diff (z : W R (A+B)) (x x' : W R A) (y y' : W R B) :
    W.gradeError h z x y ≤ W.gradeError h z x' y' +
      4 * dist z 0 * (dist x x' + dist y y') := by
  let g := W.sum h (W.pr h z) (W.res h z)
  have e := W.gradeError_nonneg h z 0 0
  rw [gradeError_eq, W.sum_zero] at e
  have d : dist g 0 ≤ dist z 0 := le_of_sq_le_sq (sub_nonneg.mp e) dist_nonneg
  have d' : dist z g ≤ 2 * dist z 0 := by
    calc
      _ ≤ dist z 0 + dist 0 g := dist_triangle ..
      _ ≤ _ := by rw [dist_comm 0, two_mul]; exact add_le_add_right d _
  have c := cross_le z g (W.sum h x' y') (W.sum h x y)
  rw [cross, dist_comm (W.sum h x' y')] at c
  have c' := c.trans (mul_le_mul d' (W.dist_sum_l1 ..) dist_nonneg (by positivity))
  rw [gradeError_eq, gradeError_eq]
  unfold g at c'
  linear_combination 2 * c'

lemma gradeError_upper (z : W R (A+B)) (x : W R A) (y : W R B) :
    W.gradeError h z x y ≤ dist z 0 ^ 2 +
      4 * dist z 0 * (dist x (x ⊓ 0) + dist y (y ⊔ 0)) := by
  refine (W.gradeError_diff h z x (x ⊓ 0) y (y ⊔ 0)).trans (add_le_add ?_ le_rfl)
  exact ((W.gradeError_mono h z inf_le_right _).trans
    (W.gradeError_anti h z _ le_sup_right)).trans (W.gradeError_zero ..)

end OAI.NumberTheory.BSD.C02.WOps
