module

public import OAI.NumberTheory.Langlands.Tits
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Lines and parallel loci

Parallel loci are closed convex zero sets of a nonnegative Busemann sum.
Equivalently they are fixed points of a slide-and-return, even for one positive time.
-/

public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands

open Langlands

variable {X : Type*} [MetricSpace X] {f : ℝ → X} {s t : ℝ}

lemma titsEnd_rev (f : ℝ → X) :
    titsEnd (fun t ↦ f (-t)) = titsBack f := rfl

lemma titsBack_rev (f : ℝ → X) :
    titsBack (fun t ↦ f (-t)) = titsEnd f := by simp [titsBack]

lemma GeoParallel.rev {x : X} (hx : GeoParallel f x) :
    GeoParallel (fun t ↦ f (-t)) x := by
  rw [GeoParallel, titsEnd_rev, titsBack_rev, neg_zero, add_comm]
  exact hx

lemma slide_nonneg (f : ℝ → X) (x : X) (ht : 0 ≤ t) :
    slide f x t = (titsEnd f).ray x t := ite_eq_left ht

@[simp] lemma slide_zero (f : ℝ → X) (x : X) : slide f x 0 = x := by simp [slide]

lemma slide_neg (f : ℝ → X) (x : X) (ht : 0 ≤ t) :
    slide f x (-t) = (titsBack f).ray x t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [slide, ite_eq_right (neg_neg_of_pos ht).not_ge, neg_neg]

lemma slide_rev (f : ℝ → X) (x : X) (t : ℝ) :
    slide (fun t ↦ f (-t)) x t = slide f x (-t) := by
  rcases le_total 0 t with ht | ht
  · rw [slide_nonneg _ _ ht, titsEnd_rev, slide_neg _ _ ht]
  rw [slide_nonneg f _ (neg_nonneg.mpr ht)]
  simpa only [neg_neg, titsBack_rev] using slide_neg (fun t ↦ f (-t)) x (neg_nonneg.mpr ht)

lemma dist_slide_le (f : ℝ → X) (x y : X) (t : ℝ) :
    dist (slide f x t) (slide f y t) ≤ dist x y := by
  unfold slide
  split <;> exact Tits.ray_dist_le ..

namespace IsGeoLine

lemma of_dist (a : ℝ) (h : ∀ s t, dist (f s) (f t) = |s - t| * a) : IsGeoLine f := by
  intro s t
  rw [h, h, sub_zero, abs_one, one_mul]

lemma ray (hf : IsGeoLine f) : IsGeoRay f :=
  fun {_ _} _ _ ↦ hf ..

lemma rev (hf : IsGeoLine f) : IsGeoLine (fun t ↦ f (-t)) := by
  apply of_dist (dist (f 1) (f 0))
  intro s t
  rw [hf, show -s - -t = -(s-t) by ring, abs_neg]

lemma shift (hf : IsGeoLine f) (s : ℝ) : IsGeoLine (fun t ↦ f (s + t)) := by
  apply of_dist (dist (f 1) (f 0))
  intro u v
  rw [hf, add_sub_add_left_eq_sub]

end IsGeoLine

variable [CAT0 X]

lemma isClosed_geoParallel (f : ℝ → X) :
    IsClosed {x | GeoParallel f x} := by
  unfold GeoParallel
  refine isClosed_eq (Continuous.add ?_ ?_) continuous_const
  all_goals exact continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_const_nhds.busemann tendsto_const_nhds tendsto_id

lemma GeoParallel.inc {x y : X} (hx : GeoParallel f x) (hy : GeoParallel f y) :
    (titsEnd f).busemann x y + (titsBack f).busemann x y = 0 := by
  unfold GeoParallel at *
  rw [← (titsEnd f).busemann_sub (f 0), ← (titsBack f).busemann_sub (f 0)]
  linarith

variable [CompleteSpace X]

namespace IsGeoLine

lemma end_speed (hf : IsGeoLine f) :
    dist (titsEnd f) 0 = dist (f 1) (f 0) := hf.ray.speed

lemma back_speed (hf : IsGeoLine f) :
    dist (titsBack f) 0 = dist (f 1) (f 0) := by
  rw [← titsEnd_rev, hf.rev.end_speed, hf (-1) (-0)]
  simp

lemma end_ray (hf : IsGeoLine f) (s : ℝ) (ht : 0 ≤ t) :
    (titsEnd f).ray (f s) t = f (s+t) := by
  have h : ∀ᶠ u in atTop, dist (f (s+u)) ((titsEnd f).ray (f 0) u) ≤
      |s| * dist (f 1) (f 0) := by
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [hf.ray.titsEnd_ray hu, hf, add_sub_cancel_right]
  simpa only [add_zero] using
    ((hf.shift s).ray.asymptotic_bounded (titsEnd f) _ _ h ht).symm

lemma back_ray (hf : IsGeoLine f) (s : ℝ) (ht : 0 ≤ t) :
    (titsBack f).ray (f s) t = f (s-t) := by
  simpa only [neg_neg, neg_add, titsEnd_rev, sub_eq_add_neg] using hf.rev.end_ray (-s) ht

lemma slide_line (hf : IsGeoLine f) (s t : ℝ) :
    slide f (f s) t = f (s+t) := by
  unfold slide
  split
  · exact hf.end_ray _ ‹_›
  · rw [hf.back_ray _ (by linarith), sub_neg_eq_add]

lemma sum_nonneg (hf : IsGeoLine f) (x : X) :
    0 ≤ (titsEnd f).busemann (f 0) x + (titsBack f).busemann (f 0) x := by
  apply ge_of_tendsto ((Tits.tendsto_dist_sub ..).add (Tits.tendsto_dist_sub ..))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hf.end_speed, hf.back_speed, hf.end_ray _ ht, hf.back_ray _ ht, ← add_mul,
    zero_add, zero_sub]
  have h := dist_triangle (f t) x (f (-t))
  rw [hf, abs_of_nonneg (by linarith), dist_comm (f t)] at h
  exact mul_nonneg (by linarith) dist_nonneg

lemma parallel_of_le (hf : IsGeoLine f) {x : X}
    (h : (titsEnd f).busemann (f 0) x + (titsBack f).busemann (f 0) x ≤ 0) :
    GeoParallel f x :=
  h.antisymm (hf.sum_nonneg x)

lemma convex_parallel (hf : IsGeoLine f) : GeoConvex {x | GeoParallel f x} := by
  intro x hx y hy t ht ht'
  simp only [mem_ofPred, GeoParallel] at hx hy
  apply hf.parallel_of_le
  refine (add_le_add (Tits.busemann_interp_le _ _ _ _ ht ht')
    (Tits.busemann_interp_le _ _ _ _ ht ht')).trans ?_
  rw [add_add_add_comm, ← mul_add, ← mul_add, hx, hy]
  simp

lemma dist_slide_base (hf : IsGeoLine f) (x : X) (t : ℝ) :
    dist (slide f x t) x = |t| * dist (f 1) (f 0) := by
  unfold slide
  split
  next ht => rw [Tits.dist_ray_base _ _ ht, hf.end_speed, abs_of_nonneg ht]
  next ht =>
    rw [Tits.dist_ray_base _ _ (by linarith), hf.back_speed, abs_of_neg (not_le.mp ht)]

lemma sum_slide_le (hf : IsGeoLine f) (x : X) (t : ℝ) :
    (titsEnd f).busemann (f 0) (slide f x t) + (titsBack f).busemann (f 0) (slide f x t) ≤
      (titsEnd f).busemann (f 0) x + (titsBack f).busemann (f 0) x := by
  rw [← (titsEnd f).busemann_add (f 0) x, ← (titsBack f).busemann_add (f 0) x,
    add_add_add_comm, add_le_iff_nonpos_right]
  unfold slide
  split
  next ht =>
    rw [Tits.busemann_ray _ _ ht, hf.end_speed]
    have h := (abs_le.mp ((titsBack f).abs_busemann x ((titsEnd f).ray x t))).2
    rw [dist_comm, Tits.dist_ray_base _ _ ht, hf.end_speed, hf.back_speed] at h
    linarith
  next ht =>
    have ht' : 0 ≤ -t := by linarith
    rw [(titsBack f).busemann_ray _ ht', hf.back_speed]
    have h := (abs_le.mp ((titsEnd f).abs_busemann x ((titsBack f).ray x (-t)))).2
    rw [dist_comm, Tits.dist_ray_base _ _ ht', hf.back_speed, hf.end_speed] at h
    linarith

lemma parallel_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) (t : ℝ) :
    GeoParallel f (slide f x t) :=
  hf.parallel_of_le ((hf.sum_slide_le _ _).trans (le_of_eq hx))

lemma parallel (hf : IsGeoLine f) (t : ℝ) : GeoParallel f (f t) := by
  have h : GeoParallel f (f 0) := by simp [GeoParallel]
  simpa only [hf.slide_line, zero_add] using hf.parallel_slide h t

lemma busemann_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) (t : ℝ) :
    (titsEnd f).busemann x (slide f x t) = -t * dist (f 1) (f 0) ^ 2 := by
  have h := hx.inc (hf.parallel_slide hx t)
  by_cases ht : 0 ≤ t
  · rw [slide_nonneg _ _ ht, Tits.busemann_ray _ _ ht, hf.end_speed]
  rw [slide, ite_eq_right ht] at h ⊢
  rw [(titsBack f).busemann_ray _ (by linarith), hf.back_speed] at h
  linarith

lemma dist_slide_sq_le (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x)
    (hy : GeoParallel f y) (t : ℝ) :
    dist (slide f x t) y ^ 2 ≤ dist x y ^ 2 +
      2 * t * (titsEnd f).busemann x y + t ^ 2 * dist (f 1) (f 0) ^ 2 := by
  unfold slide
  split
  next ht =>
    rw [← hf.end_speed]
    exact Tits.dist_ray_sq_le _ _ _ ht
  next ht =>
    have h := (titsBack f).dist_ray_sq_le x y (show 0 ≤ -t by linarith)
    have he : (titsBack f).busemann x y = -(titsEnd f).busemann x y := by
      linarith [hx.inc hy]
    rw [hf.back_speed, he] at h
    linarith

lemma slide_cancel (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) (t : ℝ) :
    slide f (slide f x t) (-t) = x := by
  have h := hf.dist_slide_sq_le (hf.parallel_slide hx t) hx (-t)
  rw [hf.dist_slide_base, mul_pow, sq_abs, Tits.busemann_comm, hf.busemann_slide hx] at h
  rw [← dist_le_zero]
  apply le_of_sq_le_sq _ le_rfl
  linarith

lemma dist_slide_sq (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x)
    (hy : GeoParallel f y) (t : ℝ) :
    dist (slide f x t) y ^ 2 = dist x y ^ 2 +
      2 * t * (titsEnd f).busemann x y + t ^ 2 * dist (f 1) (f 0) ^ 2 := by
  refine (hf.dist_slide_sq_le hx hy _).antisymm ?_
  have h := hf.dist_slide_sq_le (hf.parallel_slide hx t) hy (-t)
  rw [hf.slide_cancel hx, ← (titsEnd f).busemann_sub x, hf.busemann_slide hx] at h
  linarith

lemma dist_slide_slide_sq (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x)
    (hy : GeoParallel f y) (s t : ℝ) :
    dist (slide f x s) (slide f y t) ^ 2 = dist x y ^ 2 +
      2 * (s-t) * (titsEnd f).busemann x y + (s-t) ^ 2 * dist (f 1) (f 0) ^ 2 := by
  rw [hf.dist_slide_sq hx (hf.parallel_slide hy t), dist_comm, hf.dist_slide_sq hy hx,
    dist_comm y, Tits.busemann_comm _ y x, ← Tits.busemann_add _ x y (slide f y t),
    hf.busemann_slide hy]
  ring

lemma dist_slide (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x)
    (hy : GeoParallel f y) (t : ℝ) :
    dist (slide f x t) (slide f y t) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [hf.dist_slide_slide_sq hx hy]

lemma dist_slide_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) (s t : ℝ) :
    dist (slide f x s) (slide f x t) = |s-t| * dist (f 1) (f 0) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  simp [hf.dist_slide_slide_sq hx hx, mul_pow]

lemma slide_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) (s t : ℝ) :
    slide f (slide f x s) t = slide f x (s+t) := by
  rw [← dist_le_zero]
  apply le_of_sq_le_sq _ le_rfl
  rw [hf.dist_slide_slide_sq (hf.parallel_slide hx s) hx, hf.dist_slide_base,
    mul_pow, sq_abs, Tits.busemann_comm, hf.busemann_slide hx]
  linarith

lemma line_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) :
    IsGeoLine (slide f x) :=
  of_dist _ (hf.dist_slide_slide hx)

lemma titsEnd_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) :
    titsEnd (slide f x) = titsEnd f := by
  apply Tits.unique x
  intro t ht
  simpa only [slide_zero, slide_nonneg _ _ ht] using (hf.line_slide hx).ray.titsEnd_ray ht

lemma titsBack_slide (hf : IsGeoLine f) {x : X} (hx : GeoParallel f x) :
    titsBack (slide f x) = titsBack f := by
  apply Tits.unique x
  intro t ht
  simpa only [titsEnd_rev, neg_zero, slide_zero, slide_neg _ _ ht] using
    (hf.line_slide hx).rev.ray.titsEnd_ray ht

lemma return_estimate (hf : IsGeoLine f) (o x : X) (ht : 0 ≤ t) :
    let z := slide f (slide f x t) (-t)
    dist z o ^ 2 + 2 * t * ((titsEnd f).busemann o x + (titsBack f).busemann o z) ≤
      dist x o ^ 2 := by
  dsimp only
  rw [slide_neg _ _ ht, slide_nonneg _ _ ht, Tits.busemann_ray' _ _ _ ht,
    hf.back_speed]
  have h := (titsEnd f).dist_ray_sq_le x o ht
  have h' := (titsBack f).dist_ray_sq_le ((titsEnd f).ray x t) o ht
  rw [Tits.busemann_comm, hf.end_speed] at h
  rw [Tits.busemann_comm, hf.back_speed] at h'
  linarith

lemma parallel_iff (hf : IsGeoLine f) {x : X} (ht : 0 < t) :
    GeoParallel f x ↔ slide f (slide f x t) (-t) = x := by
  refine ⟨fun hx ↦ hf.slide_cancel hx _, fun h ↦ hf.parallel_of_le ?_⟩
  have h' := hf.return_estimate (f 0) x ht.le
  dsimp only at h'
  rw [h, add_le_iff_nonpos_right] at h'
  exact nonpos_of_mul_nonpos_right h' (by positivity)

lemma busemann_interp (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x) (hy : GeoParallel f y)
    (o : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (titsEnd f).busemann o (interp x y t) =
      (1-t) * (titsEnd f).busemann o x + t * (titsEnd f).busemann o y := by
  have h : GeoParallel f (interp x y t) := hf.convex_parallel hx hy ht ht'
  have h₁ := (titsBack f).busemann_interp_le x x y ht ht'
  rw [Tits.busemann_self] at h₁
  refine ((titsEnd f).busemann_interp_le o x y ht ht').antisymm ?_
  rw [← Tits.busemann_add _ o x y, ← Tits.busemann_add _ o x (interp x y t)]
  linarith [hx.inc h, congrArg (fun a ↦ t * a) (hx.inc hy)]

lemma interp_slide (hf : IsGeoLine f) {x y : X} (hx : GeoParallel f x) (hy : GeoParallel f y)
    (s t : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    interp (slide f x s) (slide f y t) u =
      slide f (interp x y u) ((1-u)*s + u*t) := by
  have h : GeoParallel f (interp x y u) := hf.convex_parallel hx hy hu hu'
  symm
  apply eq_interp hu hu'
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hf.dist_slide_slide_sq hx hy, hf.dist_slide_slide_sq h hx,
      dist_interp_left _ _ hu hu', Tits.busemann_comm _ _ x,
      hf.busemann_interp hx hy _ hu hu', Tits.busemann_self]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hu') dist_nonneg)
    rw [mul_pow, hf.dist_slide_slide_sq hx hy, hf.dist_slide_slide_sq h hy,
      dist_interp_right _ _ hu hu', Tits.busemann_comm _ (interp x y u) y,
      hf.busemann_interp hx hy _ hu hu', Tits.busemann_self, Tits.busemann_comm _ y x]
    exact le_of_eq (by ring)

end IsGeoLine
end OAI.NumberTheory.Langlands
