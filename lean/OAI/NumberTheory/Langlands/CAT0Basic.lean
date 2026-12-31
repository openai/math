module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# CAT(0) segments

Geodesics from comparison, reparametrization, convexity of distance, continuity.
-/

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

open Langlands

variable {X : Type*} {s t : ℝ}

lemma interp_clamp [Dist X] (x y : X) (t : ℝ) :
    interp x y (max 0 (min t 1)) = interp x y t := by
  have h : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  simp only [interp, min_eq_left h, max_eq_right (le_max_left (0 : ℝ) _)]

section Comparison

variable [PseudoMetricSpace X] {x y p : X}

lemma IsComparisonPoint.symm (h : IsComparisonPoint x y t p) :
    IsComparisonPoint y x (1 - t) p := by
  intro z
  rw [dist_comm y x]
  linear_combination h z

lemma IsComparisonPoint.dist_left_le (h : IsComparisonPoint x y t p) (ht : 0 ≤ t) :
    dist p x ≤ t * dist x y := by
  apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
  have hx := h x
  rw [dist_self, dist_comm y x] at hx
  linear_combination hx

lemma IsComparisonPoint.dist_left (h : IsComparisonPoint x y t p) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist p x = t * dist x y := by
  apply le_antisymm (h.dist_left_le ht)
  have h₁ := dist_triangle x p y
  rw [dist_comm x p] at h₁
  have h₂ := h.symm.dist_left_le (sub_nonneg.mpr ht')
  rw [dist_comm y x] at h₂
  linear_combination h₁ + h₂

lemma IsComparisonPoint.dist_right (h : IsComparisonPoint x y t p) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist p y = (1 - t) * dist x y := by
  rw [h.symm.dist_left (sub_nonneg.mpr ht') (sub_le_self _ ht), dist_comm y x]

variable [CAT0 X]

lemma comparison_interp (x y : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsComparisonPoint x y t (interp x y t) := by
  simp only [interp, min_eq_left ht', max_eq_right ht]
  exact Classical.epsilon_spec (CAT0.comparison x y t ht ht')

/-- CAT(0) comparison inequality. -/
lemma dist_interp_sq_le (x y z : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) z ^ 2 ≤ (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
      t * (1 - t) * dist x y ^ 2 :=
  comparison_interp x y ht ht' z

lemma dist_interp_left (x y : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) x = t * dist x y :=
  (comparison_interp x y ht ht').dist_left ht ht'

lemma dist_interp_right (x y : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) y = (1 - t) * dist x y :=
  (comparison_interp x y ht ht').dist_right ht ht'

/-- Robust uniqueness. The slack in the endpoint distance bounds controls
how close `p` must be to the segment. -/
lemma dist_interp_sq_le_of_le (ht : 0 ≤ t) (ht' : t ≤ 1) {d : ℝ}
    (hx : dist p x ≤ t * d) (hy : dist p y ≤ (1 - t) * d) :
    dist p (interp x y t) ^ 2 ≤ t * (1 - t) * (d ^ 2 - dist x y ^ 2) := by
  rw [dist_comm]
  have ht'' := sub_nonneg.mpr ht'
  rw [dist_comm] at hx hy
  linear_combination dist_interp_sq_le x y p ht ht'
    + (1 - t) * pow_le_pow_left₀ dist_nonneg hx 2
    + t * pow_le_pow_left₀ dist_nonneg hy 2

lemma dist_interp_eq_zero (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : dist p x ≤ t * dist x y) (hy : dist p y ≤ (1 - t) * dist x y) :
    dist p (interp x y t) = 0 := by
  apply le_antisymm _ dist_nonneg
  apply le_of_sq_le_sq _ le_rfl
  simpa using dist_interp_sq_le_of_le ht ht' hx hy

/-- Speed along a geodesic. -/
lemma dist_interp_interp (x y : X) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y s) (interp x y t) = |s - t| * dist x y := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) dist_nonneg)
    rw [mul_pow, sq_abs]
    have hc := dist_interp_sq_le x y (interp x y t) hs hs'
    rw [dist_comm x (interp ..), dist_interp_left _ _ ht ht',
      dist_comm y (interp ..), dist_interp_right _ _ ht ht'] at hc
    linear_combination hc
  · have h := abs_dist_sub_le (interp x y s) (interp x y t) x
    rwa [dist_interp_left _ _ hs hs', dist_interp_left _ _ ht ht',
      ← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := x) (y := y))] at h

/-- CAT(0) comparison applied twice. -/
lemma dist_interp_interp_sq_le (x y x' y' : X)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y s) (interp x' y' t) ^ 2 ≤
      (1 - s) * (1 - t) * dist x x' ^ 2 + (1 - s) * t * dist x y' ^ 2 +
      s * (1 - t) * dist y x' ^ 2 + s * t * dist y y' ^ 2 -
      s * (1 - s) * dist x y ^ 2 - t * (1 - t) * dist x' y' ^ 2 := by
  have h := dist_interp_sq_le x y (interp x' y' t) hs hs'
  rw [dist_comm x (interp ..), dist_comm y (interp ..)] at h
  rw [dist_comm x x', dist_comm x y', dist_comm y x', dist_comm y y']
  have hs'' := sub_nonneg.mpr hs'
  linear_combination h + (1 - s) * dist_interp_sq_le x' y' x ht ht'
    + s * dist_interp_sq_le x' y' y ht ht'

/-- Joint convexity of distance. -/
lemma dist_interp_interp_le (x y x' y' : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) (interp x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  refine (dist_triangle _ (interp x' y t) _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht') dist_nonneg)
    have h := dist_interp_interp_sq_le x y x' y ht ht' ht ht'
    rw [dist_self, dist_comm y x'] at h
    linear_combination h
  · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    have h := dist_interp_interp_sq_le x' y x' y' ht ht' ht ht'
    rw [dist_self, dist_comm y x'] at h
    linear_combination h

lemma dist_interp_le (x y z : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) z ≤ (1 - t) * dist x z + t * dist y z := by
  refine (dist_triangle _ (interp z z t) _).trans ?_
  rw [dist_interp_left z z ht ht', dist_self, mul_zero, add_zero]
  exact dist_interp_interp_le _ _ _ _ ht ht'

/-- Joint continuity. -/
lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.interp {ι : Type*} {l : Filter ι} {f g : ι → X} {h : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (hh : Tendsto h l (𝓝 t)) :
    Tendsto (fun i => Langlands.interp (f i) (g i) (h i)) l (𝓝 (Langlands.interp x y t)) := by
  let C (s : ℝ) := max 0 (min s 1)
  have Clo (s) : 0 ≤ C s := le_max_left ..
  have Chi (s) : C s ≤ 1 := max_le zero_le_one (min_le_right ..)
  have hc : Tendsto (fun i => C (h i)) l (𝓝 (C t)) :=
    tendsto_const_nhds.max (hh.min tendsto_const_nhds)
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun i => (1 - C (h i)) * dist (f i) x + C (h i) * dist (g i) y +
      |C (h i) - C t| * dist x y) l (𝓝 0) := by
    have hx := (hc.const_sub 1).mul (hf.dist (tendsto_const_nhds (x := x)))
    have hy := hc.mul (hg.dist (tendsto_const_nhds (x := y)))
    have ht := (hc.sub_const (C t)).abs.mul_const (dist x y)
    simpa using (hx.add hy).add ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb
  rw [← interp_clamp (f i), ← interp_clamp x]
  apply (dist_triangle _ (Langlands.interp x y (C (h i))) _).trans
  rw [dist_interp_interp x y (Clo _) (Chi _) (Clo _) (Chi _)]
  exact add_le_add_left (dist_interp_interp_le _ _ _ _ (Clo _) (Chi _)) _

@[fun_prop]
lemma _root_.OAI.NumberTheory.Langlands.Continuous.interp {ι : Type*} [TopologicalSpace ι] {f g : ι → X} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => Langlands.interp (f i) (g i) (h i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    (hf.tendsto i).interp (hg.tendsto i) (hh.tendsto i)

end Comparison

section Metric

variable [MetricSpace X] [CAT0 X] {x y p : X}

/-- Recognize geodesic interpolation from distances (even upper bounds suffice). -/
lemma eq_interp (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : dist p x ≤ t * dist x y) (hy : dist p y ≤ (1 - t) * dist x y) :
    p = interp x y t :=
  dist_eq_zero.mp (dist_interp_eq_zero ht ht' hx hy)

lemma IsComparisonPoint.eq (h : IsComparisonPoint x y t p) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p = interp x y t :=
  eq_interp ht ht' (h.dist_left ht ht').le (h.dist_right ht ht').le

@[simp] lemma interp_zero (x y : X) : interp x y 0 = x := by
  rw [← dist_eq_zero, dist_interp_left _ _ le_rfl zero_le_one, zero_mul]

@[simp] lemma interp_one (x y : X) : interp x y 1 = y := by
  rw [← dist_eq_zero, dist_interp_right _ _ zero_le_one le_rfl, sub_self, zero_mul]

@[simp] lemma interp_self (x : X) (t : ℝ) : interp x x t = x := by
  rw [← interp_clamp, ← dist_eq_zero,
    dist_interp_left _ _ (le_max_left ..) (max_le zero_le_one (min_le_right ..)),
    dist_self, mul_zero]

lemma interp_of_nonpos (x y : X) (ht : t ≤ 0) : interp x y t = x := by
  rw [← interp_clamp, max_eq_left ((min_le_left ..).trans ht), interp_zero]

lemma interp_of_one_le (x y : X) (ht : 1 ≤ t) : interp x y t = y := by
  rw [← interp_clamp, min_eq_right ht, max_eq_right zero_le_one, interp_one]

lemma interp_one_sub (x y : X) (t : ℝ) : interp x y (1 - t) = interp y x t := by
  rcases le_total t 0 with ht | ht
  · rw [interp_of_one_le _ _ (show 1 ≤ 1 - t by linear_combination ht), interp_of_nonpos _ _ ht]
  rcases le_total 1 t with ht' | ht'
  · rw [interp_of_nonpos _ _ (sub_nonpos.mpr ht'), interp_of_one_le _ _ ht']
  exact ((comparison_interp y x ht ht').symm.eq (sub_nonneg.mpr ht') (sub_le_self _ ht)).symm

/-- Affine reparametrization along a geodesic. -/
lemma interp_interp (x y : X) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    interp (interp x y s) (interp x y t) u = interp x y ((1 - u) * s + u * t) := by
  have hu'' := sub_nonneg.mpr hu'
  have hp : 0 ≤ (1 - u) * s + u * t := add_nonneg (mul_nonneg hu'' hs) (mul_nonneg hu ht)
  have hp' : (1 - u) * s + u * t ≤ 1 := by
    linear_combination (1 - u) * hs' + u * ht'
  symm
  apply eq_interp hu hu'
  · rw [dist_interp_interp _ _ hp hp' hs hs',
      dist_interp_interp _ _ hs hs' ht ht',
      show (1 - u) * s + u * t - s = u * (t - s) by ring,
      abs_mul, abs_of_nonneg hu, abs_sub_comm t, mul_assoc]
  · rw [dist_interp_interp _ _ hp hp' ht ht',
      dist_interp_interp _ _ hs hs' ht ht',
      show (1 - u) * s + u * t - t = (1 - u) * (s - t) by ring,
      abs_mul, abs_of_nonneg hu'', mul_assoc]

lemma interp_interp_left (x y : X) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp x (interp x y s) t = interp x y (t * s) := by
  simpa using interp_interp x y (s := 0) le_rfl zero_le_one hs hs' ht ht'

end Metric

lemma _root_.OAI.NumberTheory.Langlands.Isometry.interp {Y : Type*} [PseudoMetricSpace X] [CAT0 X]
    [MetricSpace Y] [CAT0 Y] {f : X → Y} (hf : Isometry f) (x y : X) (t : ℝ) :
    f (Langlands.interp x y t) = Langlands.interp (f x) (f y) t := by
  rw [← interp_clamp, ← interp_clamp (f x)]
  have h₁ := le_max_left 0 (min t 1)
  have h₂ := max_le zero_le_one (min_le_right t 1)
  apply eq_interp h₁ h₂
  · rw [hf.dist_eq, hf.dist_eq, dist_interp_left x y h₁ h₂]
  · rw [hf.dist_eq, hf.dist_eq, dist_interp_right x y h₁ h₂]

end OAI.NumberTheory.Langlands
