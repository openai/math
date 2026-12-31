module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Cutoff Lipschitz bound

An explicit estimate for use in the cinema map and other
exterior geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

open Real

private theorem glue_lip (x y : ℝ) : |expNegInvGlue x - expNegInvGlue y| ≤ 2 * |x-y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => z⁻¹ ^ 2 * expNegInvGlue z) ?_ ?_ trivial trivial
  · intro z _
    apply HasDerivAt.hasDerivWithinAt
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 z
  · intro z _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))]
    unfold expNegInvGlue
    split
    · simp
    next h =>
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have l := pow_div_factorial_le_exp _ (inv_pos.mpr (not_le.mp h)).le 2
      norm_num [Nat.factorial] at l
      rw [inv_pow]
      linarith only [l]

private theorem glue_lower (x : ℝ) :
    1/16 ≤ expNegInvGlue x + expNegInvGlue (1-x) := by
  have h : 1/16 ≤ expNegInvGlue (1/2) := by
    rw [expNegInvGlue, ite_eq_right (by norm_num), show -(1/2:ℝ)⁻¹ = (4:ℕ) * (-0.5:ℝ) by norm_num,
      exp_nat_mul]
    rw [show (1:ℝ)/16 = (-0.5+1)^4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (-0.5)) 4
  rcases le_total (1/2) x with l | l
  · exact le_add_of_le_of_nonneg (h.trans (expNegInvGlue.monotone l)) (expNegInvGlue.nonneg _)
  exact (h.trans (expNegInvGlue.monotone (by linarith))).trans
    (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

public theorem smooth_transition_lip (x y : ℝ) :
    |smoothTransition x - smoothTransition y| ≤ 100 * |x-y| := by
  let f := expNegInvGlue
  let d x := f x + f (1-x)
  have dl : |d x - d y| ≤ 4 * |x-y| := by
    have e := glue_lip (1-x) (1-y)
    rw [sub_sub_sub_cancel_left, abs_sub_comm y] at e
    unfold d
    rw [add_sub_add_comm]
    apply (abs_add_le ..).trans
    dsimp [f]
    linarith only [glue_lip x y, e]
  have rule (t) : smoothTransition t * d t = f t :=
    div_mul_cancel₀ _ (smoothTransition.pos_denom t).ne'
  have i : |smoothTransition y * (d x - d y)| ≤ 4 * |x-y| := by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one y)).trans dl
  have j : |smoothTransition x - smoothTransition y| * (1/16) ≤ 6 * |x-y| := by
    apply (mul_le_mul_of_nonneg_left ((glue_lower x).trans (le_abs_self (d x)))
      (abs_nonneg _)).trans
    rw [← abs_mul, sub_mul, rule, ← sub_sub_sub_cancel_right _ _ (f y), ← rule y,
      ← mul_sub]
    rw [rule, show 6 * |x-y| = 2 * |x-y| + 4 * |x-y| by ring]
    exact (abs_sub ..).trans (add_le_add (glue_lip x y) i)
  linarith only [j, abs_nonneg (x-y)]

public theorem K.smoothTransition.lip [Zoom] (x y : K) :
    |K.smoothTransition x - K.smoothTransition y| ≤ 100 * |x-y| :=
  let a := Reads.rep x
  let b := Reads.rep y
  (a.smoothTransition.sub b.smoothTransition).abs.le ((Reads.ofNat 100).mul (a.sub b).abs)
    (.of_forall (smooth_transition_lip ..))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
