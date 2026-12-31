module

public import OAI.NumberTheory.Langlands.CAT0TangentCone
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Monoid
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# First variation formula
-/

public section
open Filter Topology Set
namespace OAI.NumberTheory.Langlands
open CATangent

variable {X : Type*} [MetricSpace X] [CAT0 X]

/-- The finite hinge bound, immediate from contraction. -/
lemma geoLog_hinge (o x y : X) :
    dist o x ^ 2 + dist o y ^ 2 - 2 * pairing (geoLog o x) (geoLog o y) ≤ dist x y ^ 2 := by
  rw [← dist_geoLog_zero, ← dist_geoLog_zero o y, ← dist_sq_eq]
  exact pow_le_pow_left₀ dist_nonneg (dist_geoLog_le ..) _

private lemma short_bound {s : ℝ} (p o y : X) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * (dist p y ^ 2 - dist o y ^ 2) ≤ dist p (interp o y s) ^ 2 - s^2 * dist o y ^ 2 := by
  have h := dist_triangle p (interp o y s) y
  rw [dist_interp_right _ _ hs hs'] at h
  have hs'' := sub_nonneg.mpr hs'
  linear_combination s * pow_le_pow_left₀ dist_nonneg h 2 +
    (1-s) * sq_nonneg (dist p (interp o y s) - s * dist o y)

/-- First variation formula for squared distance, hence also for distance
away from coincidence via square root rule. Use a length-`k*t` portion of
the fixed leg to bound the difference quotient from above. This is first-order
sharp as `k` goes to infinity. -/
lemma first_variation (o x y : X) :
    Tendsto (fun t ↦ (dist (interp o x t) y ^ 2 - dist o y ^ 2) / (2 * t))
      (𝓝[>] 0) (𝓝 (-pairing (geoLog o x) (geoLog o y))) := by
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_,fun c hc ↦ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    refine hc.trans_le ((le_div_iff₀ (mul_pos zero_lt_two ht.1)).mpr ?_)
    have h := geoLog_hinge o (interp o x t) y
    rw [geoLog_interp _ _ ht.1.le ht.2, pairing_dilate _ _ ht.1.le] at h
    linear_combination h + sq_nonneg (dist o (interp o x t))
  · let d := pairing (geoLog o x) (geoLog o y)
    have hd : 0 < 2*(c+d) := by unfold d; linarith
    obtain ⟨k,hk,hk'⟩ := exists_gt (max 0 (dist o x ^ 2 / (2*(c+d)))) |>.imp
      (fun _ h ↦ max_lt_iff.mp h)
    have hv : dist (chord o x 1) (chord o y k) ^ 2 < 2*k*c + k^2 * dist o y ^ 2 := by
      rw [chord_eq, chord_eq, dist_dilate_sq _ _ zero_le_one hk.le,
        dist_geoLog_zero, dist_geoLog_zero]
      have h := (div_lt_iff₀ hd).mp hk'
      unfold d at h
      linear_combination h
    filter_upwards [eventually_pos, small k,
      ((chord_dist_limit o x y 1 k).pow 2).eventually (gt_mem_nhds hv)] with t ht hs h
    apply (div_lt_iff₀ (mul_pos zero_lt_two ht)).mpr
    rw [one_mul, div_pow, div_lt_iff₀ (sq_pos_of_pos ht)] at h
    apply lt_of_mul_lt_mul_left _ (mul_pos hk ht).le
    linear_combination h + short_bound (interp o x t) o y (mul_pos hk ht).le hs

lemma first_variation_two (x y z w : X) :
    Tendsto (fun t ↦ (dist (interp x y t) (interp z w t) ^ 2 - dist x z ^ 2) / (2*t))
      (𝓝[>] 0)
      (𝓝 (-pairing (geoLog x y) (geoLog x z) - pairing (geoLog z w) (geoLog z x))) := by
  let r (t : ℝ) := dist (interp x y t) (interp z w t) ^ 2 + dist x z ^ 2 -
      dist (interp x y t) z ^ 2 - dist (interp z w t) x ^ 2
  have hbound : Tendsto (fun t ↦ t * (dist x y * dist z w)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (dist x y * dist z w)
  have hr : Tendsto (fun t ↦ r t / (2*t)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hbound
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have h2 := mul_pos zero_lt_two ht.1
    have h := CAT0.abs_quadrilateral (interp x y t) x z (interp z w t)
    rw [dist_interp_left _ _ ht.1.le ht.2, dist_comm z, dist_interp_left _ _ ht.1.le ht.2,
      dist_comm x (interp ..)] at h
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact h.trans (le_of_eq (by ring))
  have h := ((first_variation x y z).add (first_variation z w x)).add hr
  rw [add_zero, ← sub_eq_add_neg] at h
  refine h.congr fun t ↦ ?_
  rw [dist_comm z x]
  unfold r
  ring

lemma geoLog_double_hinge (x y z w : X) :
    dist x z ^ 2 + (dist x y - dist z w)^2 -
      2 * (pairing (geoLog x y) (geoLog x z) + pairing (geoLog z w) (geoLog z x)) ≤
      dist y w ^ 2 := by
  let d := (dist x y - dist z w)^2
  have h : Tendsto (fun t ↦ (dist y w ^ 2 - dist x z ^ 2 - (1-t)*d) / 2)
      (𝓝[>] 0) (𝓝 ((dist y w ^ 2 - dist x z ^ 2 - (1-0)*d) / 2)) :=
    (Tendsto.const_sub _ ((Tendsto.const_sub _ (show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0)
      (𝓝 0) from nhdsWithin_le_nhds)).mul_const _)).div_const _
  unfold d at h
  have h' := le_of_tendsto_of_tendsto (first_variation_two x y z w) h (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [div_le_iff₀ (mul_pos zero_lt_two ht.1)]
    linear_combination dist_interp_interp_sq_le' x y z w ht.1.le ht.2)
  linear_combination 2 * h'

lemma isGeoProj_iff_pairing {S : Set X} (hS : GeoConvex S) {p : X} (hp : p ∈ S) (x : X) :
    IsGeoProj S x p ↔ ∀ y ∈ S, pairing (geoLog p y) (geoLog p x) ≤ 0 := by
  refine ⟨fun h y hy ↦ neg_nonneg.mp (ge_of_tendsto (first_variation p y x) ?_),
    fun h ↦ ⟨hp, fun y hy ↦ ?_⟩⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    refine div_nonneg ?_ (mul_nonneg (by norm_num) ht.1.le)
    rw [dist_comm, dist_comm p x]
    exact sub_nonneg.mpr ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (h.obtuse _ (hS hp hy ht.1.le ht.2)))
  · rw [dist_comm x p, dist_comm x y]
    linear_combination geoLog_hinge p y x + 2 * h y hy

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {x : ι → X} {p : X}

lemma IsGeoMean.pairing_nonpos (h : IsGeoMean s w x p) (v : CATangent p) :
    ∑ i ∈ s, w i * pairing v (geoLog p (x i)) ≤ 0 := by
  refine CATangent.induction_geoLog (P := fun v ↦ ∑ i ∈ s, w i * pairing v (geoLog p (x i)) ≤ 0) v
     (isClosed_le (by fun_prop) continuous_const)
    (fun y a ha ↦ ?_)
  simp_rw [pairing_dilate _ _ ha, mul_left_comm (w _) a, ← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos ha ?_
  have hv := tendsto_finsetSum s fun i _ ↦ (first_variation p y (x i)).const_mul (w i)
  simp only [mul_neg, Finset.sum_neg_distrib] at hv
  refine neg_nonneg.mp (ge_of_tendsto hv ?_)
  filter_upwards [eventually_pos] with t ht
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
  exact div_nonneg (sub_nonneg.mpr
    ((le_add_of_nonneg_right (mul_nonneg h.weights.pos.le (sq_nonneg _))).trans (h.variance _)))
    (mul_nonneg (by norm_num) ht.le)

lemma IsGeoMean.of_pairing_nonpos (hw : GeoWeights s w)
    (h : ∀ y, ∑ i ∈ s, w i * pairing (geoLog p y) (geoLog p (x i)) ≤ 0) :
    IsGeoMean s w x p := by
  refine ⟨hw,fun y ↦ ?_⟩
  have aux {a b : ℝ} (h : b ≤ 0) : a ≤ a - b := by linarith
  refine (aux (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 2) (h y))).trans ?_
  simp only [geoEnergy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have := hw.nonneg i hi
  linear_combination w i * geoLog_hinge p y (x i)

lemma IsGeoMean.logs (h : IsGeoMean s w x p) :
    IsConeWeightedSum s w (fun i ↦ geoLog p (x i)) 0 :=
  ⟨h.weights.nonneg, fun v ↦ by
    simpa only [zero_pairing, pairing_comm v] using h.pairing_nonpos v, by simp⟩

end OAI.NumberTheory.Langlands
