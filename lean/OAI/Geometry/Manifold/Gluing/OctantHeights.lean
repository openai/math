import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Geometry.Manifold.Gluing.HeightInterpolation
import OAI.Geometry.Manifold.Gluing.RoundingHeight

/-!
Estimates on successive intervals of the log ratio verify the derivative and width bounds needed to
match the two orders of rounding a triple corner.
-/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

open Function Filter Real _root_.Topology Set Finset Rounding
open scoped BigOperators
noncomputable section

namespace LogIntervals

set_option maxHeartbeats 800000 in
theorem bounds_0_0p081 (t : ℝ) (ht : 1 ≤ t) (ha : 0 ≤ log t) (hb : log t ≤ 0.081) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0 0.081 1 1.0844 0.5 0.5809 0 0.2435 1.185 3.6 0.8767
   1.4752 (-0.4172)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · have h := step_neg 0; rw [neg_zero] at h; linarith
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 1.3858) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 1.3857 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p081_0p123 (t : ℝ) (ht : 1 ≤ t) (ha : 0.081 ≤ log t) (hb : log t ≤ 0.123) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.081 0.123 1.0843 1.131 0.5807 0.6225 0.2429 0.3703
   1.0927 3.3344 1.166 1.4671 (-0.5997)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 1.3855) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 1.6482) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 1.6481 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p123_0p153 (t : ℝ) (ht : 1 ≤ t) (ha : 0.123 ≤ log t) (hb : log t ≤ 0.153) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.123 0.153 1.1308 1.1654 0.6223 0.6518 0.3696 0.4609
   1.0568 3.2598 1.3219 1.4405 (-0.6895)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 1.6479) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 1.8715) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 1.8714 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p153_0p176 (t : ℝ) (ht : 1 ≤ t) (ha : 0.153 ≤ log t) (hb : log t ≤ 0.176) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.153 0.176 1.1653 1.1925 0.6517 0.6741 0.4605 0.5306
   1.0312 3.2175 1.4086 1.4137 (-0.7277)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 1.8713) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 2.068) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 2.0679 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p176_0p196 (t : ℝ) (ht : 1 ≤ t) (ha : 0.176 ≤ log t) (hb : log t ≤ 0.196) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.176 0.196 1.1924 1.2166 0.674 0.6933 0.5302 0.5914
   1.0154 3.2038 1.479 1.3914 (-0.7596)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 2.0677) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 2.2601) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 2.26 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p196_0p213 (t : ℝ) (ht : 1 ≤ t) (ha : 0.196 ≤ log t) (hb : log t ≤ 0.213) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.196 0.213 1.2165 1.2375 0.6932 0.7095 0.591 0.6433
   0.9988 3.1873 1.5197 1.3698 (-0.7687)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 2.2598) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 2.4414) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 2.4413 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p213_0p229 (t : ℝ) (ht : 1 ≤ t) (ha : 0.213 ≤ log t) (hb : log t ≤ 0.229) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.213 0.229 1.2373 1.2574 0.7093 0.7245 0.6426 0.692
   0.9876 3.186 1.5604 1.3516 (-0.7818)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 2.441) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 2.6294) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 1 2.6293 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p229_0p244 (t : ℝ) (ht : 1 ≤ t) (ha : 0.229 ≤ log t) (hb : log t ≤ 0.244) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.229 0.244 1.2573 1.2764 0.7244 0.7385 0.6915 0.7378
   0.9753 3.1825 1.5886 1.3337 (-0.7854)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 2.629) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 2.8231) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 1.6802 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p244_0p259 (t : ℝ) (ht : 1 ≤ t) (ha : 0.244 ≤ log t) (hb : log t ≤ 0.259) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.244 0.259 1.2763 1.2957 0.7383 0.7523 0.7372 0.7837
   0.9656 3.1876 1.6186 1.3175 (-0.7918)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 2.8226) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 3.036) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 1.7424 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p259_0p274 (t : ℝ) (ht : 1 ≤ t) (ha : 0.259 ≤ log t) (hb : log t ≤ 0.274) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.259 0.274 1.2956 1.3153 0.7521 0.7659 0.783 0.8295
   0.9545 3.191 1.641 1.301 (-0.7921)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 3.0353) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 3.2707) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 1.8085 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p274_0p29 (t : ℝ) (ht : 1 ≤ t) (ha : 0.274 ≤ log t) (hb : log t ≤ 0.29) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.274 0.29 1.3151 1.3365 0.7657 0.7802 0.8287 0.8783 0.945
   3.2025 1.6676 1.2853 (-0.7961)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 3.2697) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 3.5488) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 1.8838 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p29_0p306 (t : ℝ) (ht : 1 ≤ t) (ha : 0.29 ≤ log t) (hb : log t ≤ 0.306) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.29 0.306 1.3364 1.3581 0.78 0.7943 0.8777 0.9273 0.9306
   3.2036 1.6781 1.2676 (-0.7859)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 3.5472) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 3.8593) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 1.9645 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p306_0p324 (t : ℝ) (ht : 1 ≤ t) (ha : 0.306 ≤ log t) (hb : log t ≤ 0.324) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.306 0.324 1.3579 1.3827 0.794 0.8098 0.9264 0.9822
   0.9205 3.2221 1.7032 1.2519 (-0.788)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 3.8571) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 4.2548) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 2.0627 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p324_0p344 (t : ℝ) (ht : 1 ≤ t) (ha : 0.324 ≤ log t) (hb : log t ≤ 0.344) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.324 0.344 1.3826 1.4106 0.8095 0.8265 0.9814 1.0429
   0.9061 3.2372 1.7198 1.2342 (-0.7815)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 4.2513) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 4.7625) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 2.1823 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p344_0p366 (t : ℝ) (ht : 1 ≤ t) (ha : 0.344 ≤ log t) (hb : log t ≤ 0.366) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.344 0.366 1.4105 1.442 0.8262 0.8444 1.0421 1.1098
   0.8876 3.2501 1.7292 1.2151 (-0.768)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 4.7565) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 5.4224) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 2.3286 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p366_0p391 (t : ℝ) (ht : 1 ≤ t) (ha : 0.366 ≤ log t) (hb : log t ≤ 0.391) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.366 0.391 1.4419 1.4785 0.844 0.8638 1.1087 1.1851 0.866
   3.2664 1.7366 1.1956 (-0.7519)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 5.412) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 6.3364) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 2 2.5172 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p391_0p421 (t : ℝ) (ht : 1 ≤ t) (ha : 0.391 ≤ log t) (hb : log t ≤ 0.421) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.391 0.421 1.4784 1.5236 0.8633 0.8857 1.1838 1.2745
   0.8423 3.2951 1.7489 1.1761 (-0.7379)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 6.3173) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 7.7437) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 3 1.9784 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p421_0p457 (t : ℝ) (ht : 1 ≤ t) (ha : 0.421 ≤ log t) (hb : log t ≤ 0.457) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.421 0.457 1.5234 1.5794 0.885 0.9098 1.2726 1.3799
   0.8083 3.3197 1.7488 1.1551 (-0.7121)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 7.7031) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 10.0806) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 3 2.1602 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p457_0p501 (t : ℝ) (ht : 1 ≤ t) (ha : 0.457 ≤ log t) (hb : log t ≤ 0.501) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.457 0.501 1.5793 1.6504 0.9089 0.9356 1.3777 1.5052
   0.7603 3.3381 1.7338 1.1336 (-0.6738)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 9.9834) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 14.5215) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 3 2.4397 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p501_0p557 (t : ℝ) (ht : 1 ≤ t) (ha : 0.501 ≤ log t) (hb : log t ≤ 0.557) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.501 0.557 1.6503 1.7455 0.9343 0.962 1.502 1.6575 0.6963
   3.3564 1.7087 1.1149 (-0.6277)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 14.2345) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 25.289) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 4 2.2425 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p557_0p63 (t : ℝ) (ht : 1 ≤ t) (ha : 0.557 ≤ log t) (hb : log t ≤ 0.63) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.557 0.63 1.7454 1.8777 0.9601 0.985 1.6528 1.8416 0.6038
   3.3522 1.6544 1.1013 (-0.5623)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 24.1083) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 65.2781) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 5 2.3065 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p63_0p727 (t : ℝ) (ht : 1 ≤ t) (ha : 0.63 ≤ log t) (hb : log t ≤ 0.727) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.63 0.727 1.8775 2.0689 0.9826 0.998 1.8355 2.0639 0.4777
   3.3168 1.5669 1.0994 (-0.4791)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 56.7728) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_upper (by norm_num) (by norm_num) (L := 477.2908) (by norm_num) ?_
     (by norm_num)
   refine Exponential.exp_upper_of_pow _ 7 2.4137 (by norm_num) (by norm_num [Exponential.exponent])
     (by norm_num [Exponential.exponent]) ?_ (by norm_num)
   norm_num [Exponential.exponent, Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 800000 in
theorem bounds_0p727_0p85 (t : ℝ) (ht : 1 ≤ t) (ha : 0.727 ≤ log t) (hb : log t ≤ 0.85) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.727 0.85 2.0688 2.3397 0.9963 1 2.0593 2.3398 0.3311
   3.2763 1.4628 1.1115 (-0.3876)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 276.4642) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · exact smoothTransition.le_one _

set_option maxHeartbeats 800000 in
theorem bounds_0p85_0p88 (t : ℝ) (ht : 1 ≤ t) (ha : 0.85 ≤ log t) (hb : log t ≤ 0.88) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_endpoints 0.85 0.88 2.3395 2.411 0.9998 1 2.3389 2.4111 0.028 2.4906
   0.9281 1.0262 (-0.0534)
     (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 8333.2744) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · exact smoothTransition.le_one _

set_option maxHeartbeats 800000 in
theorem bounds_0p88_1 (t : ℝ) (ht : 1 ≤ t) (ha : 0.88 ≤ log t) (hb : log t ≤ 1) :
    -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 refine IntervalBound.bounds_of_deriv_le 0.88 1 2.4107 2.7184 0.9999 1 2.4103 2.7185 0.1 3.0318
   1.2104 1.11 (-0.2148)
     (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     ht ha hb
 · apply Exponential.exp_lower (by norm_num) ; norm_num [Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · apply Exponential.exp_upper (by norm_num) (by norm_num) ; norm_num [Exponential.taylorUpper, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · refine Exponential.step_lower (by norm_num) (by norm_num) (L := 30986.6026) (by norm_num) ?_
     (by norm_num)
   apply Exponential.exp_lower (by norm_num [Exponential.exponent]); norm_num [Exponential.exponent, Exponential.taylorLower, Finset.sum_range_succ, Nat.factorial]
 · exact fun s _ _ => smoothTransition.le_one _
 · intro s h _; exact Exponential.deriv_step_upper h

end LogIntervals

end

end OAI.Geometry.Manifold.Gluing.OctantHeights.DerivativeEstimates

/-! The diagonal derivative is uniformly ≥1. -/

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set _root_.Topology Filter Real Rounding
open scoped BigOperators
noncomputable section

open DerivativeEstimates DerivativeEstimates.LogIntervals
namespace DerivativeEstimates
variable {t : ℝ}

lemma coefficient_bounds (h : 1 ≤ t) : -1.2 ≤ yCoeff t ∧ xCoeff t + yCoeff t ≤ 1.65 := by
 have hb : 0 ≤ log t := log_nonneg h

 by_cases e1 : log t ≤ 0.081
 · exact bounds_0_0p081 t h hb e1
 by_cases e2 : log t ≤ 0.123
 · exact bounds_0p081_0p123 t h (le_of_lt (not_le.mp e1)) e2
 by_cases e3 : log t ≤ 0.153
 · exact bounds_0p123_0p153 t h (le_of_lt (not_le.mp e2)) e3
 by_cases e4 : log t ≤ 0.176
 · exact bounds_0p153_0p176 t h (le_of_lt (not_le.mp e3)) e4
 by_cases e5 : log t ≤ 0.196
 · exact bounds_0p176_0p196 t h (le_of_lt (not_le.mp e4)) e5
 by_cases e6 : log t ≤ 0.213
 · exact bounds_0p196_0p213 t h (le_of_lt (not_le.mp e5)) e6
 by_cases e7 : log t ≤ 0.229
 · exact bounds_0p213_0p229 t h (le_of_lt (not_le.mp e6)) e7
 by_cases e8 : log t ≤ 0.244
 · exact bounds_0p229_0p244 t h (le_of_lt (not_le.mp e7)) e8
 by_cases e9 : log t ≤ 0.259
 · exact bounds_0p244_0p259 t h (le_of_lt (not_le.mp e8)) e9
 by_cases e10 : log t ≤ 0.274
 · exact bounds_0p259_0p274 t h (le_of_lt (not_le.mp e9)) e10
 by_cases e11 : log t ≤ 0.29
 · exact bounds_0p274_0p29 t h (le_of_lt (not_le.mp e10)) e11
 by_cases e12 : log t ≤ 0.306
 · exact bounds_0p29_0p306 t h (le_of_lt (not_le.mp e11)) e12
 by_cases e13 : log t ≤ 0.324
 · exact bounds_0p306_0p324 t h (le_of_lt (not_le.mp e12)) e13
 by_cases e14 : log t ≤ 0.344
 · exact bounds_0p324_0p344 t h (le_of_lt (not_le.mp e13)) e14
 by_cases e15 : log t ≤ 0.366
 · exact bounds_0p344_0p366 t h (le_of_lt (not_le.mp e14)) e15
 by_cases e16 : log t ≤ 0.391
 · exact bounds_0p366_0p391 t h (le_of_lt (not_le.mp e15)) e16
 by_cases e17 : log t ≤ 0.421
 · exact bounds_0p391_0p421 t h (le_of_lt (not_le.mp e16)) e17
 by_cases e18 : log t ≤ 0.457
 · exact bounds_0p421_0p457 t h (le_of_lt (not_le.mp e17)) e18
 by_cases e19 : log t ≤ 0.501
 · exact bounds_0p457_0p501 t h (le_of_lt (not_le.mp e18)) e19
 by_cases e20 : log t ≤ 0.557
 · exact bounds_0p501_0p557 t h (le_of_lt (not_le.mp e19)) e20
 by_cases e21 : log t ≤ 0.63
 · exact bounds_0p557_0p63 t h (le_of_lt (not_le.mp e20)) e21
 by_cases e22 : log t ≤ 0.727
 · exact bounds_0p63_0p727 t h (le_of_lt (not_le.mp e21)) e22
 by_cases e23 : log t ≤ 0.85
 · exact bounds_0p727_0p85 t h (le_of_lt (not_le.mp e22)) e23
 by_cases e24 : log t ≤ 0.88
 · exact bounds_0p85_0p88 t h (le_of_lt (not_le.mp e23)) e24
 by_cases e25 : log t ≤ 1
 · exact bounds_0p88_1 t h (le_of_lt (not_le.mp e24)) e25
 have e := lt_of_not_ge e25
 have p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h
 have v : deriv step (log t) = 0 := by
   exact IsLocalMax.deriv_eq_zero <| .of_forall fun _=> by rw [step_high (le_of_lt e)]; exact smoothTransition.le_one _
 rw [Coefficients.sum_eq]
 rw [show yCoeff t = 0 from ?_, show base t = 1 from ?_]; constructor <;> norm_num
 have at_angle : angle t=t:= by rw [angle,slope_high (le_of_lt e),exp_log p]
 · rw [base, at_angle]; field_simp; norm_num
 have at_angle : angle t=t:= by rw [angle,slope_high (le_of_lt e),exp_log p]
 rw [yCoeff, logDerivative, angularTerm, slopeDeriv, step_high (le_of_lt e), v, at_angle, exp_log p]; field_simp; ring

lemma partial_bounds_of_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
  1 ≤ partialX x y + partialY x y ∧ partialX x y + partialY x y ≤ 1.65 ∧ -1.2 ≤ partialX x y ∧
    -1.2 ≤ partialY x y := by
 have hb := (partial_eq_coeff hx hy)
 rw [hb.1, hb.2]
 have g : 1≤ y/x := by rwa [one_le_div hx]
 exact ⟨one_le_sum g, (coefficient_bounds g).2, (by have v := xCoeff_nonneg g; linarith), (coefficient_bounds g).1⟩

lemma partial_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  1 ≤ partialX x y + partialY x y ∧ partialX x y + partialY x y ≤ 1.65 ∧ -1.2 ≤ partialX x y ∧
    -1.2 ≤ partialY x y := by
 rcases le_total x y with h|h
 · exact partial_bounds_of_le hx hy h
 rw [partial_swap hx hy, ← partial_swap hy hx]
 obtain ⟨A, B, C, D⟩ := partial_bounds_of_le hy hx h
 rw [add_comm]; exact ⟨A, B, D, C⟩

end DerivativeEstimates

end

end OAI.Geometry.Manifold.Gluing.OctantHeights

namespace OAI.Geometry.Manifold.Gluing.OctantHeights

open Function Set Filter _root_.Topology NNReal
open scoped BigOperators ContDiff NNReal

open DerivativeEstimates Rounding Rounding.Height
noncomputable section
namespace DerivativeEstimates

abbrev heightMap := (fun x => (polarMap x).2)

lemma partialX_eq_fderiv {x y : ℝ} (p : 0 < x) (q : 0 < y) : partialX x y = hx heightMap x y := by
 let g (t : ℝ) : ℝ×ℝ := (t, y)
 have e : heightMap ∘ g = fun t : ℝ => OctantHeights.height t y := rfl
 have k : HasDerivAt g (1, 0) x := HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const ..)
 exact (((polarMap_smooth _ p q).snd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
     k).deriv

lemma partialY_eq_fderiv {x y : ℝ} (p : 0 < x) (q : 0 < y) : partialY x y = hy heightMap x y := by
 let g (t : ℝ) : ℝ×ℝ := (x, t)
 have e : heightMap ∘ g = fun t : ℝ => OctantHeights.height x t := rfl
 have k : HasDerivAt g (0, 1) y := HasDerivAt.prodMk (hasDerivAt_const ..) (hasDerivAt_id' _)
 exact (((polarMap_smooth _ p q).snd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
     k).deriv

theorem derivativeBounds : DerivativeBounds heightMap where
 smooth := fun x y => (polarMap_smooth _ x y).snd
 pos := fun x y => (polarMap_spec x y).vpos
 dx p q := by rw [← partialX_eq_fderiv p q]; obtain ⟨t,k,h,w⟩:=partial_bounds p q; constructor <;> linarith
 dy p q := by rw [← partialY_eq_fderiv p q]; obtain ⟨t,k,h,w⟩:=partial_bounds p q; constructor <;> linarith
 diag p q := by rw [diagDeriv_eq_add,← partialX_eq_fderiv p q, ← partialY_eq_fderiv p q]; obtain ⟨t,k,h,w⟩:=partial_bounds p q; constructor <;> linarith

theorem increasingHeights : IncreasingHeights where
 left := by
   rintro ⟨a, b, c⟩ ⟨i, j, k⟩
   obtain ⟨d, q, r⟩ := derivativeBounds.left_diag_bounds i j k
   exact ⟨_, lt_of_lt_of_le (by norm_num) q.1, r⟩
 right := by
   rintro ⟨a, b, c⟩ ⟨i, j, k⟩
   obtain ⟨d, q, r⟩ := derivativeBounds.right_diag_bounds i j k
   exact ⟨_, lt_of_lt_of_le (by norm_num) q.1, r⟩

private theorem left_eq_iterated (a b c : ℝ≥0) :
    leftHeight (a, b, c) = left Height.height ((a : ℝ), (b : ℝ), (c : ℝ)) := by
 unfold Height.left; rw [Height.height_eq_snd, Height.height_eq_snd]; rfl

private theorem right_eq_iterated (a b c : ℝ≥0) :
    rightHeight (a, b, c) = right Height.height ((a : ℝ), (b : ℝ), (c : ℝ)) := by
 unfold Height.right; rw [Height.height_eq_snd, Height.height_eq_snd]; rfl

private lemma minCoord_eq (a b c : ℝ≥0) :
    minCoord (a, b, c) = min (min (a : ℝ) (b : ℝ)) (c : ℝ) := by
  unfold minCoord; simp [min_assoc]

private lemma maxCoord_eq (a b c : ℝ≥0) :
    (maxCoord (a, b, c) : ℝ) = max (max (a : ℝ) (b : ℝ)) (c : ℝ) := by
  unfold maxCoord; simp [max_assoc]

lemma height_bounds (x : Octant) :
    (19/20)^2*minCoord x ≤ leftHeight x ∧ leftHeight x ≤ (33/20)^2* minCoord x ∧
    (19/20)^2*minCoord x ≤ rightHeight x ∧ rightHeight x ≤ (33/20)^2* minCoord x := by
 rcases x with ⟨x, y, z⟩
 rw [left_eq_iterated, right_eq_iterated, minCoord_eq]
 obtain ⟨A, B⟩ :=
   (height_derivBounds derivativeBounds).iterated_bounds continuous_height.continuousOn
     (fun x _ => height_zero_right x) (fun x _ => height_zero_left x) x.property y.property
     z.property
 exact ⟨A.1, A.2, B.1, B.2⟩

lemma eq_of_separated (x : Octant) (A : ℝ≥0) (h : minCoord x ≤ (A : ℝ))
    (g : 240 *A ≤ maxCoord x) :
    leftHeight x = rightHeight x := by
 have e := height_bounds x
 rcases x with ⟨x, y, z⟩
 rw [left_eq_iterated, right_eq_iterated]

 refine (height_derivBounds derivativeBounds).assoc_of_separated x.2 y.2 z.2 (Or.inl ?_)
 have yx := e.2.1
 rw [← maxCoord_eq, ← left_eq_iterated]
 have l : (240:ℝ) * A ≤ ↑(maxCoord (x,y,z)) := by exact_mod_cast g
 linarith

def widthControl : WidthControl where
 s := 3
 one_lt := by norm_num
 left_lower x := by linarith [(height_bounds x).1,show 0 ≤ minCoord x from (by unfold minCoord; positivity)]
 left_upper x := by linarith [(height_bounds x).2.1, show 0 ≤ minCoord x from (by unfold minCoord; positivity)]
 right_lower x := by linarith [(height_bounds x).2.2.1, show 0 ≤ minCoord x from (by unfold minCoord; positivity)]
 right_upper x := by linarith [(height_bounds x).2.2.2, show 0 ≤ minCoord x from (by unfold minCoord; positivity)]
 agree x h := by
   refine ⟨240*⟨x, h.le⟩, fun y i j => ?_⟩
   exact eq_of_separated y ⟨x, h.le⟩ i j

open HeightMatch

def heightMatch : HeightMatch := widthControl.heightMatch increasingHeights

end DerivativeEstimates

end

end OAI.Geometry.Manifold.Gluing.OctantHeights
