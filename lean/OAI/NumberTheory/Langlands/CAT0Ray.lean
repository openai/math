module

public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rays and the Tits metric
-/

public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] {s t : ℝ}

lemma IsGeoRay.dist_zero {f : ℝ → X} (hf : IsGeoRay f) (ht : 0 ≤ t) :
    dist (f t) (f 0) = t * dist (f 1) (f 0) := by
  simpa only [sub_zero, abs_of_nonneg ht] using hf ht (le_refl 0)

lemma IsGeoRay.interp [CAT0 X] {f : ℝ → X} (hf : IsGeoRay f)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    interp (f s) (f t) u = f ((1 - u) * s + u * t) := by
  have hu₁ : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have h : 0 ≤ (1 - u) * s + u * t := by positivity
  refine (eq_interp hu hu' ?_ ?_).symm
  · rw [hf h hs, hf hs ht, show (1-u)*s+u*t-s = u*(t-s) by ring, abs_mul,
      abs_of_nonneg hu, abs_sub_comm t, mul_assoc]
  · rw [hf h ht, hf hs ht, show (1-u)*s+u*t-t = (1-u)*(s-t) by ring, abs_mul,
      abs_of_nonneg hu₁, mul_assoc]

lemma IsGeoRay.interp_zero [CAT0 X] {f : ℝ → X} (hf : IsGeoRay f)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Langlands.interp (f 0) (f t) (s / t) = f s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have ht := hs.trans_le hst
  rw [hf.interp le_rfl ht.le (by positivity) ((div_le_one ht).mpr hst),
    mul_zero, zero_add, div_mul_cancel₀ _ ht.ne']

namespace Tits

lemma dist_ray_base (ξ : Tits X) (x : X) (ht : 0 ≤ t) :
    dist (ξ.ray x t) x = t * dist ξ 0 := by
  simpa only [ray_zero, sub_zero, abs_of_nonneg ht] using ξ.dist_ray x ht (le_refl 0)

lemma isGeoRay (ξ : Tits X) (x : X) : IsGeoRay (ξ.ray x) := by
  intro s t hs ht
  rw [ray_zero, dist_ray_base _ _ zero_le_one, dist_ray _ _ hs ht, one_mul]

lemma dist_ray_clamp (ξ : Tits X) (x : X) (s t : ℝ) :
    dist (ξ.ray x s) (ξ.ray x t) = |max s 0 - max t 0| * dist ξ 0 := by
  have h (u : ℝ) : ξ.ray x (max u 0) = ξ.ray x u := by
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, ray_zero, ray_nonpos _ _ hu]
    · rw [max_eq_left hu]
  simpa only [h] using ξ.dist_ray x (le_max_right s _) (le_max_right t _)

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.tits_ray {ι : Type*} {l : Filter ι}
    {ξ : ι → Tits X} {ξ₀ : Tits X} {x : ι → X} {x₀ : X} {a : ι → ℝ} {a₀ : ℝ}
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hx : Tendsto x l (𝓝 x₀))
    (ha : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun i ↦ (ξ i).ray (x i) (a i)) l (𝓝 (ξ₀.ray x₀ a₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ha' := ha.max (tendsto_const_nhds (x := 0))
  have h := ((hx.dist tendsto_const_nhds (b := x₀)).add
    (ha'.mul (hξ.dist tendsto_const_nhds (b := ξ₀)))).add
    ((ha'.sub_const (max a₀ 0)).abs.mul_const (dist ξ₀ 0))
  simp only [dist_self, mul_zero, add_zero, sub_self, abs_zero, zero_mul] at h
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) h
  refine (dist_triangle _ (ξ₀.ray x₀ (a i)) _).trans (add_le_add ?_ ?_)
  · refine (dist_triangle _ ((ξ i).ray x₀ (a i)) _).trans (add_le_add
      ((ξ i).ray_dist_le ..) ?_)
    rcases le_total (a i) 0 with h | h
    · rw [ray_nonpos _ _ h, ray_nonpos _ _ h, dist_self, max_eq_right h, zero_mul]
    rw [max_eq_left h]
    exact dist_ray_le _ _ _ h
  · exact (dist_ray_clamp ..).le

variable [CAT0 X]

lemma interp_ray_div (ξ : Tits X) (x : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    interp x (ξ.ray x t) (s / t) = ξ.ray x s := by
  simpa only [ray_zero] using (ξ.isGeoRay x).interp_zero hs hst

lemma ratio_mono (ξ η : Tits X) (x : X) (hs : 0 < s) (hst : s ≤ t) :
    dist (ξ.ray x s) (η.ray x s) / s ≤ dist (ξ.ray x t) (η.ray x t) / t := by
  have ht := hs.trans_le hst
  rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
  have h := dist_interp_interp_le x (ξ.ray x t) x (η.ray x t)
    (div_nonneg hs.le ht.le) ((div_le_one ht).mpr hst)
  rwa [interp_ray_div _ _ hs.le hst, interp_ray_div _ _ hs.le hst, dist_self,
    mul_zero, zero_add] at h

omit [CAT0 X] in
lemma ratio_base_le (ξ η : Tits X) (x y x' y' : X) (ht : 0 < t) :
    dist (ξ.ray x t) (η.ray y t) / t ≤ dist (ξ.ray x' t) (η.ray y' t) / t +
      (dist x x' + dist y y') / t := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ ht.le
  have h := dist_triangle4 (ξ.ray x t) (ξ.ray x' t) (η.ray y' t) (η.ray y t)
  rw [dist_comm (η.ray y' t)] at h
  linarith [ξ.ray_dist_le x x' t, η.ray_dist_le y y' t]

lemma tendsto_ratio (ξ η : Tits X) (x y : X) :
    Tendsto (fun t ↦ dist (ξ.ray x t) (η.ray y t) / t) atTop (𝓝 (dist ξ η)) := by
  have h (a : ℝ) : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup
      (show (ratios ξ η).Nonempty from ⟨0, mem_insert ..⟩) hb
    rcases hc with rfl | ⟨p, s, hs, rfl⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using hbc.trans_le (by positivity)
    filter_upwards [eventually_ge_atTop s,
      (h (dist p x + dist p y)).eventually (gt_mem_nhds (sub_pos.mpr hbc))] with t ht he
    linarith [ξ.ratio_mono η p hs ht, ξ.ratio_base_le η p p x y (hs.trans_le ht)]
  · intro b hb
    filter_upwards [eventually_gt_atTop 0,
      (h (dist x x + dist y x)).eventually (gt_mem_nhds (sub_pos.mpr hb))] with t ht he
    linarith [ξ.ratio_base_le η x y x x ht,
      (div_le_iff₀' ht).mpr (dist_ray_le ξ η x ht.le)]

lemma unique_asymptotic {ξ η : Tits X} (x y : X)
    (h : Tendsto (fun t ↦ dist (ξ.ray x t) (η.ray y t) / t) atTop (𝓝 0)) :
    ξ = η :=
  dist_eq_zero.mp (tendsto_nhds_unique (tendsto_ratio ..) h)

lemma unique {ξ η : Tits X} (x : X) (h : ∀ t, 0 ≤ t → ξ.ray x t = η.ray x t) : ξ = η := by
  apply unique_asymptotic x x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h t ht, dist_self, zero_div]

end Tits

/-- If a ray tracks a direction at sublinear error, it is the ray of that direction. -/
lemma IsGeoRay.asymptotic [CAT0 X] {f : ℝ → X} (hf : IsGeoRay f)
    (ξ : Tits X) (y : X)
    (h : Tendsto (fun t ↦ dist (f t) (ξ.ray y t) / t) atTop (𝓝 0)) (hs : 0 ≤ s) :
    f s = ξ.ray (f 0) s := by
  rw [← dist_le_zero]
  have hy : Tendsto (fun t : ℝ ↦ dist y (f 0) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := (h.add hy).const_mul s
  rw [add_zero, mul_zero] at H
  apply ge_of_tendsto H
  filter_upwards [eventually_gt_atTop s] with t hst
  have ht := hs.trans_lt hst
  have h' := dist_interp_interp_le (f 0) (f t) (f 0) (ξ.ray (f 0) t)
    (div_nonneg hs ht.le) ((div_le_one ht).mpr hst.le)
  rw [hf.interp_zero hs hst.le, ξ.interp_ray_div _ hs hst.le, dist_self, mul_zero, zero_add] at h'
  apply h'.trans
  rw [← add_div, ← mul_div_assoc, ← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (dist_triangle ..).trans (add_le_add le_rfl (ξ.ray_dist_le ..))

lemma IsGeoRay.asymptotic_bounded [CAT0 X] {f : ℝ → X} (hf : IsGeoRay f)
    (ξ : Tits X) (y : X) (M : ℝ)
    (h : ∀ᶠ t in atTop, dist (f t) (ξ.ray y t) ≤ M) (hs : 0 ≤ s) :
    f s = ξ.ray (f 0) s := by
  apply hf.asymptotic ξ y _ hs
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := M) |>.div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop 0] with t ht using (by positivity)
  · filter_upwards [eventually_gt_atTop 0, h] with t ht ht'
    exact div_le_div_of_nonneg_right ht' ht.le

lemma IsGeoRay.of_dist {f : ℝ → X} (a : ℝ)
    (h : ∀ ⦃s t⦄, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t| * a) :
    IsGeoRay f := by
  intro s t hs ht
  rw [h hs ht, h zero_le_one le_rfl, sub_zero, abs_one, one_mul]

lemma Tits.ray_ray [CAT0 X] (ξ : Tits X) (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ξ.ray (ξ.ray x s) t = ξ.ray x (s + t) := by
  have hf : IsGeoRay (fun t ↦ ξ.ray x (s + t)) := by
    apply IsGeoRay.of_dist (dist ξ 0)
    intro a b ha hb
    rw [ξ.dist_ray _ (add_nonneg hs ha) (add_nonneg hs hb), add_sub_add_left_eq_sub]
  have h : ∀ᶠ t in atTop, dist (ξ.ray x (s + t)) (ξ.ray x t) ≤ s * dist ξ 0 := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [ξ.dist_ray _ (add_nonneg hs ht) ht, add_sub_cancel_right, abs_of_nonneg hs]
  simpa only [add_zero] using (hf.asymptotic_bounded ξ x _ h ht).symm

end OAI.NumberTheory.Langlands
