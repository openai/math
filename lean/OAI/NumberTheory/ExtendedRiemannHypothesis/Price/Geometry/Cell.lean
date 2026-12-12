module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic
-- Also bring in the angular measure for downstream API modules.
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs

/-! # Supports and widths

`K.support` bundles the support function of a cell as a piecewise linear function.
Dual identity for intersections (inf-convolution) comes later.

`K.width` is defined from the Gaussian width of its vertices; in a later
module we express it via angular integration against half arc length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

/-- Support function of a cell. -/
def support (K : Cell) : PL :=
  K.vertices.sup' K.vertices_nonempty fun x => (Pair.mk x 0).pl

/-- Width of a cell. -/
def width (K : Cell) : ℝ := Flat.width K.vertices

variable (K L : Cell)

lemma cvx_support : K.support.Cvx :=
  ⟨K.vertices.image (fun x => Pair.mk x 0), K.vertices_nonempty.image _, by
    rw [support, Finset.sup'_image]
    rfl⟩

lemma support_eq (P : Plane) :
    K.support P = K.vertices.sup' K.vertices_nonempty fun x => ⟪x, P⟫ := by
  simp [support]

private lemma convex_half (P : Plane) (r : ℝ) : Convex ℝ {x | ⟪x, P⟫ ≤ r} := by
  simp_rw [real_inner_comm P]
  exact convex_halfSpace_le (innerSL ℝ P).toLinearMap.isLinear _

/-- The defining inequality for the support. -/
lemma support_le {P : Plane} {r : ℝ} :
    K.support P ≤ r ↔ ∀ x ∈ K, ⟪x, P⟫ ≤ r := by
  rw [support_eq, Finset.sup'_le_iff]
  exact K.vertices_subset_iff (convex_half ..)

lemma inner_le_support {x : Plane} (hx : x ∈ K) (P : Plane) :
    ⟪x, P⟫ ≤ K.support P :=
  K.support_le.mp le_rfl _ hx

lemma support_attained (P : Plane) : ∃ x ∈ K, K.support P = ⟪x, P⟫ := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun x => ⟪x, P⟫)
  exact ⟨x, K.vertices_subset hx, (K.support_eq _).trans h⟩

lemma support_nonneg : 0 ≤ K.support := by
  intro P
  change 0 ≤ _
  simpa using K.inner_le_support K.zero_mem P

lemma support_nonneg_apply (P : Plane) : 0 ≤ K.support P := K.support_nonneg P

lemma support_mono : Monotone support :=
  fun _ L h _ => (support_le _).mpr fun _ hx => L.inner_le_support (h hx) _

lemma support_le_radius (P : Plane) : K.support P ≤ K.radius * ‖P‖ :=
  K.support_le.mpr fun _ hx =>
    (real_inner_le_norm ..).trans <|
      mul_le_mul_of_nonneg_right (K.norm_le_radius hx) (norm_nonneg _)

/-- The support function determines the cell, by separation. -/
lemma mem_iff {x : Plane} : x ∈ K ↔ ∀ P, ⟪x, P⟫ ≤ K.support P := by
  refine ⟨fun h => K.inner_le_support h, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, c, hK, hx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  let P := (InnerProductSpace.toDual ℝ Plane).symm f
  obtain ⟨y, hy, hP⟩ := K.support_attained P
  have eq (z : Plane) : ⟪z, P⟫ = f z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  specialize h P
  rw [hP, eq, eq] at h
  exact (hx.trans_le h).not_gt (hK y hy)

@[simp] lemma support_le_support : K.support ≤ L.support ↔ K ≤ L :=
  ⟨fun h _ hx => L.mem_iff.mpr fun P => (K.inner_le_support hx P).trans (h P),
   fun h => support_mono h⟩

@[simp] lemma support_zero : (0 : Cell).support = 0 := by
  apply le_antisymm _ (support_nonneg _)
  intro P
  change _ ≤ 0
  simp [support_le]

@[simp] lemma support_at_zero : K.support 0 = 0 := by
  apply le_antisymm _ (K.support_nonneg_apply _)
  simp [support_le]

@[simp] lemma support_sup : (K ⊔ L).support = K.support ⊔ L.support := by
  apply le_antisymm _ (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  intro P
  rw [support_le]
  change (((K ⊔ L : Cell) : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ max (K.support P) (L.support P)})
  rw [coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_half ..)
  · exact K.support_le.mp (le_max_left ..)
  · exact L.support_le.mp (le_max_right ..)

@[simp] lemma support_add : (K + L).support = K.support + L.support := by
  ext P
  change _ = K.support P + L.support P
  refine le_antisymm ((support_le _).mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_support hx _) (L.inner_le_support hy _)
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    obtain ⟨y, hy, hy'⟩ := L.support_attained P
    rw [hx', hy', ← inner_add_left]
    exact (K + L).inner_le_support ⟨x, hx, y, hy, rfl⟩ _

lemma support_smul_eval (a : ℝ) (P : Plane) : (a • K).support P = K.support (a • P) := by
  refine le_antisymm ((support_le _).mpr ?_) (K.support_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [real_inner_smul_left, ← real_inner_smul_right]
    exact K.inner_le_support hx _
  · intro x hx
    rw [real_inner_smul_right, ← real_inner_smul_left]
    exact (a • K).inner_le_support ⟨x, hx, rfl⟩ _

lemma homog_support : K.support.Homog := by
  intro a ha P
  refine le_antisymm (K.support_le.mpr ?_) ?_
  · intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (K.inner_le_support hx _) ha
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    rw [hx', ← real_inner_smul_right]
    exact K.inner_le_support hx _

lemma support_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).support = a • K.support := by
  ext P
  rw [support_smul_eval]
  exact K.homog_support a ha _

lemma support_hull_le (s : Finset Plane) {P : Plane} {r : ℝ} :
    (hull s).support P ≤ r ↔ 0 ≤ r ∧ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
  refine ⟨fun h => ⟨((hull s).support_nonneg_apply _).trans h,
    fun _ hx => ((hull s).inner_le_support (mem_hull hx) _).trans h⟩, ?_⟩
  rintro ⟨h0, h⟩
  rw [support_le]
  change (hull s : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ r}
  rw [coe_hull]
  exact convexHull_min (Set.insert_subset (by simpa using h0) h) (convex_half ..)

@[simp] lemma support_seg (x P : Plane) : (seg x).support P = max ⟪x, P⟫ 0 :=
  eq_of_forall_ge_iff fun _ => by rw [seg, support_hull_le, max_le_iff]; simp [and_comm]

/-- To compute support one can maximize on any generating set, not just vertices. -/
lemma support_of_convexHull (s : Finset Plane) (hs : s.Nonempty)
    (h : convexHull ℝ (s : Set Plane) = K) (P : Plane) :
    K.support P = s.sup' hs (fun x => ⟪x, P⟫) := by
  apply le_antisymm
  · rw [support_le]
    change (K : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ _}
    rw [← h]
    exact convexHull_min (fun _ hx => Finset.le_sup' (fun x => ⟪x, P⟫) hx) (convex_half ..)
  · rw [Finset.sup'_le_iff]
    exact fun x hx => K.inner_le_support (show x ∈ (K : Set Plane) from
      h ▸ subset_convexHull _ _ hx) P

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
