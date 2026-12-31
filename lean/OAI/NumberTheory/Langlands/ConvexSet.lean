module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Geodesically convex sets
-/

@[expose] public section

open Set

namespace OAI.NumberTheory.Langlands

open Langlands

variable {X : Type*}

section
variable [Dist X] {s t : Set X}

lemma GeoConvex.interp_mem (h : GeoConvex s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) (t : ℝ) :
    interp x y t ∈ s := by
  rw [← interp_clamp]
  exact h hx hy (le_max_left ..) (max_le zero_le_one (min_le_right ..))

lemma geoConvex_univ : GeoConvex (univ : Set X) :=
  fun _ _ _ _ _ _ _ => trivial

lemma geoConvex_empty : GeoConvex (∅ : Set X) :=
  fun _ hx => hx.elim

lemma GeoConvex.inter (hs : GeoConvex s) (ht : GeoConvex t) : GeoConvex (s ∩ t) :=
  fun _ hx _ hy _ ha ha' => ⟨hs hx.1 hy.1 ha ha', ht hx.2 hy.2 ha ha'⟩

lemma geoConvex_iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, GeoConvex (s i)) :
    GeoConvex (⋂ i, s i) :=
  fun _ hx _ hy _ ha ha' => mem_iInter.mpr fun i =>
    hs i (mem_iInter.mp hx i) (mem_iInter.mp hy i) ha ha'

lemma geoConvex_iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, GeoConvex (s i))
    (hd : Directed (· ⊆ ·) s) :
    GeoConvex (⋃ i, s i) := by
  intro x hx y hy t ht ht'
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  obtain ⟨j, hy⟩ := mem_iUnion.mp hy
  obtain ⟨k, hi, hj⟩ := hd i j
  exact mem_iUnion.mpr ⟨k, hs k (hi hx) (hj hy) ht ht'⟩

/-- Geodesic convex hull. -/
def geoConvexHull (s : Set X) := ⋂ (t) (_ : s ⊆ t) (_ : GeoConvex t), t

lemma geoConvex_geoConvexHull (s : Set X) : GeoConvex (geoConvexHull s) :=
  geoConvex_iInter fun _ => geoConvex_iInter fun _ => geoConvex_iInter fun h => h

lemma subset_geoConvexHull (s : Set X) : s ⊆ geoConvexHull s :=
  subset_iInter fun _ => subset_iInter fun h => subset_iInter fun _ => h

lemma geoConvexHull_min (hst : s ⊆ t) (ht : GeoConvex t) : geoConvexHull s ⊆ t :=
  iInter_subset_of_subset t (iInter_subset_of_subset hst (iInter_subset _ ht))

lemma geoConvexHull_mono (hst : s ⊆ t) : geoConvexHull s ⊆ geoConvexHull t :=
  geoConvexHull_min (hst.trans (subset_geoConvexHull _)) (geoConvex_geoConvexHull _)

/-- Induction over a convex hull. -/
lemma geoConvexHull_induction {p : X → Prop} {x} (hx : x ∈ geoConvexHull s)
    (base : ∀ x ∈ s, p x) (step : ∀ x ∈ geoConvexHull s, ∀ y ∈ geoConvexHull s, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → p x → p y → p (interp x y t)) :
    p x := by
  have : geoConvexHull s ⊆ geoConvexHull s ∩ {x | p x} :=
    geoConvexHull_min (fun y hy => ⟨subset_geoConvexHull s hy, base y hy⟩)
      (fun y hy z hz t ht ht' => ⟨geoConvex_geoConvexHull s hy.1 hz.1 ht ht',
        step y hy.1 z hz.1 t ht ht' hy.2 hz.2⟩)
  exact (this hx).2

variable {Y : Type*} [Dist Y] {f : X → Y}

lemma GeoConvex.image (hs : GeoConvex s)
    (hf : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (interp x y t) = interp (f x) (f y) t) :
    GeoConvex (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht ht'
  exact ⟨_, hs hx hy ht ht', hf _ hx _ hy _ ht ht'⟩

lemma GeoConvex.preimage {s : Set Y} (hs : GeoConvex s)
    (hf : ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 → f (interp x y t) = interp (f x) (f y) t) :
    GeoConvex (f ⁻¹' s) := by
  intro x hx y hy t ht ht'
  rw [mem_preimage, hf x y t ht ht']
  exact hs hx hy ht ht'

end

lemma geoConvex_singleton [MetricSpace X] [CAT0 X] (x : X) : GeoConvex ({x} : Set X) := by
  rintro _ rfl _ rfl _ _ _
  simp

variable [PseudoMetricSpace X] [CAT0 X] {s : Set X}

lemma geoConvex_closedBall (x : X) (r : ℝ) : GeoConvex (Metric.closedBall x r) := by
  intro y hy z hz t ht ht'
  have hs := sub_nonneg.mpr ht'
  apply (dist_interp_le y z x ht ht').trans
  linear_combination (1 - t) * Metric.mem_closedBall.mp hy + t * Metric.mem_closedBall.mp hz

lemma geoConvex_ball (x : X) (r : ℝ) : GeoConvex (Metric.ball x r) := by
  intro y hy z hz t ht ht'
  have h := geoConvex_closedBall x (max (dist y x) (dist z x))
  have hi := h (x := y) (y := z) (Metric.mem_closedBall.mpr (le_max_left ..))
    (Metric.mem_closedBall.mpr (le_max_right ..)) ht ht'
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hi) (max_lt hy hz)

lemma GeoConvex.closure (hs : GeoConvex s) : GeoConvex (closure s) := by
  intro x hx y hy t ht ht'
  have hm : MapsTo (fun p => interp p.1 p.2 t) (s ×ˢ s) s :=
    fun _ hp => hs hp.1 hp.2 ht ht'
  have hp : (x, y) ∈ _root_.closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  have h := hm.closure (continuous_fst.interp continuous_snd continuous_const) hp
  exact h

lemma _root_.OAI.NumberTheory.Langlands.Isometry.geoConvex_range {Y : Type*} [MetricSpace Y] [CAT0 Y] {f : X → Y}
    (hf : Isometry f) : GeoConvex (range f) := by
  rw [← image_univ]
  exact geoConvex_univ.image (fun x _ y _ t _ _ => hf.interp x y t)

end OAI.NumberTheory.Langlands
