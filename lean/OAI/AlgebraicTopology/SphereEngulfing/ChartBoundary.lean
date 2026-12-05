module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.AlgebraicTopology.ChartEngulfing.SingleCore

namespace OAI

@[expose] public section

/-!
A Euclidean chart of dimension at least two exhausts a connected noncompact manifold when its
complement is locally finite.
-/
namespace AlgebraicTopology.SphereEngulfing
open Set Filter Metric Function _root_.Topology TopologicalSpace

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Parametrize the exterior by the radius and a point on the unit sphere.
lemma exterior (p : 1 < Module.rank ℝ E) (r : ℝ) (z : 0 ≤ r) :
    IsConnected ((closedBall (0 : E) r)ᶜ) := by
  let f : ℝ × E → E := fun x => x.1 • x.2
  let S : Set (ℝ × E) := Ioi r ×ˢ sphere (0 : E) 1
  have W : IsConnected S := isConnected_Ioi.prod (isConnected_sphere p _ zero_le_one)
  rw [show (closedBall (0 : E) r)ᶜ = f '' S from ?_]; exact W.image f (by fun_prop)
  ext x
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro a
    have H := lt_of_le_of_lt z a
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨a, ?_⟩, ?_⟩
    · change ‖x‖⁻¹ • x ∈ sphere (0 : E) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg H.le,
        inv_mul_cancel₀ H.ne']
    dsimp only [f]
    rw [smul_smul, mul_inv_cancel₀ H.ne', one_smul]
  rintro ⟨⟨u, y⟩, ⟨hu, h⟩, rfl⟩
  change r < u at hu
  change y ∈ sphere (0 : E) 1 at h
  dsimp only [f]
  rw [norm_smul, Real.norm_of_nonneg (z.trans hu.le), mem_sphere_zero_iff_norm.mp h, mul_one]
  exact hu

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {f : E → X}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma isolate (finiteOnCompact : ∀ C : Set X, IsCompact C → ((range f)ᶜ ∩ C).Finite)
    {x : X} (U : Set X) (u : IsOpen U) (xU : x ∈ U) :
    ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧ K \ {x} ⊆ range f := by
  classical
  obtain ⟨C, hC, hxC, basepoint⟩ := exists_compact_subset u xU
  let F := ((range f)ᶜ ∩ C) \ {x}
  have small : F.Finite := (finiteOnCompact C hC).subset sdiff_subset
  obtain ⟨K, hK, hxK, n⟩ := exists_compact_subset (isOpen_interior.inter small.isClosed.isOpen_compl)
    (show x ∈ interior C ∩ Fᶜ from ⟨hxC, fun h => h.2 rfl⟩)
  refine ⟨K, hK, hxK, n.trans (inter_subset_left.trans (interior_subset.trans basepoint)), fun y hy => ?_⟩
  by_contra H
  exact (n hy.1).2 ⟨⟨H, interior_subset (n hy.1).1⟩, hy.2⟩

variable [NoncompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] in
lemma outside (K : Set X) (k : IsCompact K) : Kᶜ.Nonempty := by
  by_contra q
  have h : K = univ := eq_univ_of_forall fun y => by
    by_contra hy
    exact q ⟨y, hy⟩
  exact (not_compactSpace_iff.mpr inferInstance) ⟨h ▸ k⟩

variable [PreconnectedSpace X] [ProperSpace E]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup E] in
lemma dense (finiteOnCompact : ∀ C : Set X, IsCompact C → ((range f)ᶜ ∩ C).Finite) :
    DenseRange f := by
  intro x
  apply _root_.mem_closure_iff.mpr
  intro U u xU
  obtain ⟨K, hK, hxK, n, k⟩ := isolate finiteOnCompact U u xU
  by_contra H
  have only : interior K = {x} := by
    refine le_antisymm (fun y h => ?_) (singleton_subset_iff.mpr hxK)
    by_contra q
    exact H ⟨y, n (interior_subset h), k ⟨interior_subset h, q⟩⟩
  obtain ⟨y, m⟩ := outside ({x} : Set X) isCompact_singleton
  exact m (show y ∈ ({x} : Set X) from (show ({x} : Set X) = univ from
    IsClopen.eq_univ ⟨isClosed_singleton, only ▸ isOpen_interior⟩ (singleton_nonempty _)) ▸ mem_univ y)

/-- Any open chart from `ℝ^n (n>1)` with locally finite complement is already global.
This applies to a puncture carrying the given homology classes.
-/
theorem chart_surjective
    (p : 1 < Module.rank ℝ E) (hf : IsOpenEmbedding f)
    (finiteOnCompact : ∀ C : Set X, IsCompact C → ((range f)ᶜ ∩ C).Finite) :
    Function.Surjective f := by
  classical
  let D := dense finiteOnCompact
  intro x
  change x ∈ range f
  by_contra q
  obtain ⟨K, hK, hxK, n, k⟩ := isolate finiteOnCompact univ isOpen_univ (mem_univ x)
  let B := f ⁻¹' (K \ interior K)
  have wall : K \ interior K ⊆ range f := by
    rintro y ⟨hY, iY⟩
    apply k
    refine ⟨hY, fun z => ?_⟩
    rw [mem_singleton_iff] at z; exact iY (z ▸ hxK)
  have hB : IsCompact B := by
    apply hf.isEmbedding.isCompact_iff.mpr
    rw [show f '' B = _ from image_preimage_eq_of_subset wall]
    exact hK.inter_right isOpen_interior.isClosed_compl
  obtain ⟨r, L⟩ := hB.isBounded.subset_closedBall 0
  let I := closedBall (0 : E) (max r 0)
  have hI : IsCompact (f '' I) := (isCompact_closedBall ..).image hf.continuous
  let S := f '' Iᶜ
  have Sconn : IsConnected S :=
    (exterior p _ (le_max_right r 0)).image f hf.continuous.continuousOn
  have cover : S ⊆ interior K ∪ Kᶜ := by
    rintro y ⟨w, hW, rfl⟩
    by_cases e : f w ∈ interior K
    · exact Or.inl e
    exact Or.inr fun t => hW (closedBall_subset_closedBall (le_max_left r 0) (L (show w ∈ B from ⟨t, e⟩)))
  have inside : (S ∩ interior K).Nonempty := by
    obtain ⟨y, ⟨hy, miss⟩, w, rfl⟩ := _root_.mem_closure_iff.mp (D x) (interior K ∩ (f '' I)ᶜ)
      (isOpen_interior.inter hI.isClosed.isOpen_compl) ⟨hxK, fun h => q (image_subset_range _ _ h)⟩
    exact ⟨_, ⟨w, fun h => miss ⟨w, h, rfl⟩, rfl⟩, hy⟩
  obtain ⟨z, hz⟩ := outside _ (hK.union hI)
  have out : (S ∩ Kᶜ).Nonempty := by
    obtain ⟨y, hy, w, rfl⟩ := _root_.mem_closure_iff.mp (D z) _ (hK.union hI).isClosed.isOpen_compl hz
    exact ⟨_, ⟨w, fun h => hy (Or.inr ⟨w, h, rfl⟩), rfl⟩, fun h => hy (Or.inl h)⟩
  obtain ⟨y, _, h, h'⟩ := Sconn.2 _ _ isOpen_interior hK.isClosed.isOpen_compl cover inside out
  exact h' (interior_subset h)

end AlgebraicTopology.SphereEngulfing

namespace AlgebraicTopology.SphereEngulfing
open Set Filter Metric Function _root_.Topology TopologicalSpace

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [ProperSpace E]
  {f : E → X}

omit [NormedSpace ℝ E] [CompactSpace X] in
lemma meets_complement (hf : IsOpenEmbedding f) {C D U V : Set X}
    (hc : IsClosed C) (hu : IsOpen U) (m : (range f)ᶜ = C ∪ D)
    (inside : C ⊆ U) (out : D ⊆ V) (sep : Disjoint U V) (ne : C.Nonempty) (r : ℝ) :
    ((f '' (closedBall 0 r)ᶜ) ∩ U).Nonempty := by
  classical
  by_contra q
  let I := closedBall (0 : E) r
  have hi : IsCompact (f '' I) := (isCompact_closedBall ..).image hf.continuous
  have equals : C = U ∩ (f '' I)ᶜ := by
    ext x
    constructor
    · intro h
      constructor
      · exact inside h
      have hp : x ∈ (range f)ᶜ := m.symm ▸ mem_union_left D h
      exact fun z => hp (image_subset_range _ _ z)
    rintro ⟨s, t⟩
    have y : x ∈ (range f)ᶜ := by
      rintro ⟨w, rfl⟩
      exact q ⟨f w, ⟨w, fun h => t ⟨w, h, rfl⟩, rfl⟩, s⟩
    exact (show x ∈ C ∪ D from m ▸ y).resolve_right fun h => disjoint_left.mp sep s (out h)
  have cu : C = univ := IsClopen.eq_univ ⟨hc, equals ▸ (hu.inter hi.isClosed.isOpen_compl)⟩ ne
  exact (show f 0 ∈ (range f)ᶜ from by rw [m, cu]; exact Or.inl (mem_univ _)) (mem_range_self _)

theorem connectedRemainder (p : 1 < Module.rank ℝ E) (hf : IsOpenEmbedding f) :
    IsPreconnected ((range f)ᶜ) := by
  apply isPreconnected_closed_iff.mpr
  intro U V u v m ne ge
  classical
  let C := (range f)ᶜ ∩ U
  let D := (range f)ᶜ ∩ V
  by_contra q
  have hc : IsClosed C := hf.isOpen_range.isClosed_compl.inter u
  have hd : IsClosed D := hf.isOpen_range.isClosed_compl.inter v
  obtain ⟨W, Z, w, z, i, o, d⟩ := normal_separation hc hd
    (disjoint_left.mpr fun x h k => q ⟨x, h.1, h.2, k.2⟩)
  have cut : (range f)ᶜ = C ∪ D := by
    refine le_antisymm (fun x h => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases m h with h'|h'; exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]
  let B := f ⁻¹' (W ∪ Z)ᶜ
  have wall : (W ∪ Z)ᶜ ⊆ range f := by
    intro x h
    by_contra g
    exact h (union_subset_union i o (cut ▸ g))
  have hB : IsCompact B := by
    apply hf.isEmbedding.isCompact_iff.mpr
    rw [show f '' B = _ from image_preimage_eq_of_subset wall]
    exact (w.union z).isClosed_compl.isCompact
  obtain ⟨r, L⟩ := hB.isBounded.subset_closedBall 0
  let I := closedBall (0 : E) (max r 0)
  let S := f '' Iᶜ
  have Sconn : IsConnected S :=
    (exterior p _ (le_max_right r 0)).image f hf.continuous.continuousOn
  have sub : S ⊆ W ∪ Z := by
    rintro x ⟨y, t, rfl⟩
    by_contra k
    exact t (closedBall_subset_closedBall (le_max_left r 0) (L (show y ∈ B from k)))
  obtain ⟨x, _, hW, hZ⟩ := Sconn.2 W Z w z sub
    (meets_complement hf hc w cut i o d ne (max r 0))
    (meets_complement hf hd z (cut.trans (union_comm ..)) o i d.symm ge (max r 0))
  exact disjoint_left.mp d hW hZ

end AlgebraicTopology.SphereEngulfing

end
end OAI

/-! Engulfing a single chart boundary in the punctured manifold suffices for sphere recognition. -/

namespace OAI

@[expose] public section

namespace AlgebraicTopology.SphereEngulfing
open Set _root_.Topology Filter Metric Function TopologicalSpace
open AlgebraicTopology.Compactification.Stereographic
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]

/-- Necessarily engulfing that sphere in the puncture engulfs the whole exterior of `e`.
No assumptions on frontier of the new chart.-/
theorem core_engulfed_of_boundary_in_chart (p : 1 < Module.rank ℝ E)
    {e : E → X} (he : IsOpenEmbedding e) (r : ℝ) (z : 0 < r)
    {f : E → away (e 0)} (hf : IsOpenEmbedding f)
    (walls : e '' sphere 0 r ⊆ range (Subtype.val ∘ f)) :
    (e '' ball 0 r)ᶜ ⊆ range (Subtype.val ∘ f) := by
  let i : away (e 0) → X := Subtype.val
  have hi : IsOpenEmbedding i := (isOpen_compl_singleton (x := e 0)).isOpenEmbedding_subtypeVal
  let L := (range (i ∘ f))ᶜ
  let C := e '' closedBall 0 r
  let U := e '' ball 0 r
  have l : IsPreconnected L := connectedRemainder p (hi.comp hf)
  have BL : L ⊆ U ∪ Cᶜ := by
    classical
    intro x hx
    by_cases h : x ∈ C
    · left
      obtain ⟨t, p, rfl⟩ := h
      refine ⟨t, mem_ball.mpr ?_, rfl⟩
      have d : dist t 0 ≠ r := fun g => hx (walls ⟨t, g, rfl⟩)
      exact lt_of_le_of_ne (mem_closedBall.mp p) d
    right; exact h
  have sub : U ⊆ C := image_mono ball_subset_closedBall
  have inside : L ⊆ U := by
    apply (l.subset_or_subset (he.isOpenMap _ isOpen_ball)
      ((isCompact_closedBall ..).image he.continuous).isClosed.isOpen_compl
      sub.disjoint_compl_right BL).resolve_right
    intro out
    have x : e 0 ∈ L := by rintro ⟨w, hw⟩; exact (f w).property hw
    exact out x (sub ⟨0, mem_ball_self z, rfl⟩)
  intro x hx
  by_contra q
  exact hx (inside q)

theorem sphere_iff_sphere_chart [SecondCountableTopology X]
    {e : EuclideanSpace ℝ (Fin 4) → X} (he : IsOpenEmbedding e)
    (r : ℝ) (z : 0 < r) :
    Nonempty (X ≃ₜ S4) ↔
      ∃ f : EuclideanSpace ℝ (Fin 4) → away (e 0),
        IsOpenEmbedding f ∧ e '' sphere 0 r ⊆ range (Subtype.val ∘ f) := by
  constructor
  · intro h
    obtain ⟨F⟩ := (punct_iff _).1 h
    refine ⟨F.symm, F.symm.isOpenEmbedding, fun x hx => ?_⟩
    have hx' : x ∈ away (e 0) := by
      rintro g
      obtain ⟨w, h, rfl⟩ := hx
      have eq : w = 0 := he.injective g
      rw [eq, mem_sphere, dist_self] at h
      exact z.ne h
    refine ⟨F ⟨x, hx'⟩,?_⟩
    simp
  · rintro ⟨f, hf, h⟩
    rw [ChartEngulfing.sphere_iff_single_core he]
    exact ⟨f, hf, Subset.trans (compl_subset_compl.mpr (image_subset_range e _))
      (core_engulfed_of_boundary_in_chart
        (Module.one_lt_rank_of_one_lt_finrank
          (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) by simp))
        he r z hf h)⟩

end AlgebraicTopology.SphereEngulfing

end

end OAI
