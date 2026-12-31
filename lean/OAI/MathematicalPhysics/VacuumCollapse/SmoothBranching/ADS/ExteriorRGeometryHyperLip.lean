module

import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round

/-!
# Bounding hyperbolic differences

A simple bound in the zoom field for the hyperbolic functions as used
in the round-ray expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

open ZoomCalc

variable [Zoom] {x y : K}

public theorem ZoomCalc.K.exp_lip_four (hx : x ≤ 4) (hy : y ≤ 4) :
    |K.exp x - K.exp y| ≤ 100 * |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  have ok : ExpOK 4 := by simpa only [map_ofNat] using ExpOK.real 4
  rw [abs_of_nonneg (sub_nonneg.mpr (K.exp_le_exp (ok.of_le hx) h))]
  have ok' : ExpOK (y-x) := .of_nonpos (sub_nonpos.mpr h)
  calc
    K.exp x - K.exp y = K.exp x * (1 - K.exp (y-x)) := by
      rw [mul_sub, mul_one, ← K.exp_add (ok.of_le hx) ok', add_sub_cancel]
    _ ≤ K.exp x * |x-y| := by
      refine mul_le_mul_of_nonneg_left ?_ (K.exp_nonneg (ok.of_le hx))
      rw [abs_of_nonneg (sub_nonneg.mpr h), ← neg_sub y x, le_neg, neg_sub]
      exact le_sub_iff_add_le.mpr (K.add_one_le_exp ok')
    _ ≤ _ := mul_le_mul_of_nonneg_right ((K.exp_le_exp ok hx).trans (by
      rw [← map_ofNat (K.real) 100, ← map_ofNat (K.real) 4, K.exp_real]
      apply K.real_strictMono.monotone
      rw [show (4:ℝ) = ↑(4:ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by norm_num))) (abs_nonneg _)

namespace Ext.Relay.Geod.Round

private theorem epm (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    |K.exp x - K.exp y| + |K.exp (-x) - K.exp (-y)| ≤ 100 * |x-y| * 2 := by
  rw [mul_two]
  refine add_le_add (K.exp_lip_four (le_trans (le_abs_self _) hx) (le_trans (le_abs_self _) hy)) ?_
  simpa only [neg_sub_neg, abs_sub_comm y x] using
    K.exp_lip_four (le_trans (neg_le_abs _) hx) (le_trans (neg_le_abs _) hy)

public theorem cosh_lip (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    |cosh x - cosh y| ≤ 100 * |x-y| := by
  unfold cosh
  rw [← sub_div, abs_div, abs_of_pos (zero_lt_two (α := K)),
    div_le_iff₀ zero_lt_two, add_sub_add_comm]
  exact (abs_add_le _ _).trans (epm hx hy)

public theorem sinh_lip (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    |sinh x - sinh y| ≤ 100 * |x-y| := by
  unfold sinh
  rw [← sub_div, abs_div, abs_of_pos (zero_lt_two (α := K)),
    div_le_iff₀ zero_lt_two, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (epm hx hy)

end Ext.Relay.Geod.Round

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
