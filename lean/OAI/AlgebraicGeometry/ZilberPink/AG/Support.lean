module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ZBasic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Constructible sets across models

`sch s` transports any constructible set of points to a constructible set
in the scheme. `sch` commutes with constructible operations.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z}

lemma exists_lc_mem {T : Type*} [TopologicalSpace T] {s : Set T} (h : IsConstructible s)
    {x : T} (hx : x ∈ s) : ∃ u : Set T, IsLocallyClosed u ∧ x ∈ u ∧ u ⊆ s := by
  suffices ∃ u : Set T, IsLocallyClosed u ∧ x ∈ u ∧ ∀ y ∈ u, y ∈ s ↔ x ∈ s from
    this.imp fun _ ⟨h₁,h₂,h₃⟩ => ⟨h₁,h₂,fun y hy => (h₃ y hy).mpr hx⟩
  clear hx
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact u hu _ =>
    by_cases h : x ∈ u
    · exact ⟨_,hu.isLocallyClosed,h,fun _ hy => iff_of_true hy h⟩
    · exact ⟨_,hu.isClosed_compl.isLocallyClosed,h,fun _ hy => iff_of_false hy h⟩
  | union s _ t _ hs ht =>
    obtain ⟨u,hu,hxu,hs⟩ := hs
    obtain ⟨v,hv,hxv,ht⟩ := ht
    exact ⟨_,hu.inter hv,⟨hxu,hxv⟩,fun y hy => or_congr (hs y hy.1) (ht y hy.2)⟩
  | compl s _ hs =>
    obtain ⟨u,hu,hxu,hs⟩ := hs
    exact ⟨_,hu,hxu,fun y hy => not_congr (hs y hy)⟩

lemma nonempty_closedPoints {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    {s : Set T} (h : IsConstructible s) (hn : s.Nonempty) :
    (s ∩ closedPoints T).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,hu,hx,hus⟩ := exists_lc_mem h hx
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints ⟨_,hx⟩ hu
  exact ⟨y, hus hy, hy'⟩

variable {s t : Set X} {u v : Set (model X).X}

attribute [local instance high] zar

lemma zk_preimage_supp (hu : IsConstructible u) : ZK (supp ⁻¹' u) :=
  constr_preimage supp_isEmbedding.continuous hu

lemma nonempty_preimage_supp (hu : IsConstructible u) (hn : u.Nonempty) :
    (supp ⁻¹' u).Nonempty := by
  have := LocallyOfFiniteType.jacobsonSpace (model X).π
  have h := nonempty_closedPoints hu hn
  rw [← range_supp (X := X)] at h
  obtain ⟨x,hx,y,rfl⟩ := h
  exact ⟨y,hx⟩

lemma preimage_supp_subset_iff (hu : IsConstructible u) (hv : IsConstructible v) :
    supp ⁻¹' u ⊆ supp ⁻¹' v ↔ u ⊆ v := by
  refine ⟨fun h x hx => ?_, fun h => preimage_mono h⟩
  by_contra hv'
  obtain ⟨y,hy,hny⟩ := nonempty_preimage_supp (hu.sdiff hv) ⟨x,hx,hv'⟩
  exact hny (h hy)

lemma supp_constructible_ext (hu : IsConstructible u) (hv : IsConstructible v)
    (h : supp ⁻¹' u = supp ⁻¹' v) : u = v :=
  ((preimage_supp_subset_iff hu hv).mp h.subset).antisymm
    ((preimage_supp_subset_iff hv hu).mp h.symm.subset)

/-- Associated constructible set in the scheme. -/
def sch (s : Set X) : Set (model X).X :=
  Classical.epsilon fun u => IsConstructible u ∧ supp ⁻¹' u = s

lemma ZK.sch_spec (hs : ZK s) : IsConstructible (sch s) ∧ supp ⁻¹' sch s = s := by
  apply Classical.epsilon_spec (p := fun u => IsConstructible u ∧ supp ⁻¹' u = s)
  unfold ZK at hs
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ h _ =>
    obtain ⟨u,hu,rfl⟩ := supp_isEmbedding.isInducing.isOpen_iff.mp h
    exact ⟨u,constr_open hu,rfl⟩
  | union _ _ _ _ hs ht =>
    obtain ⟨u,hu,rfl⟩ := hs
    obtain ⟨v,hv,rfl⟩ := ht
    exact ⟨_,hu.union hv,rfl⟩
  | compl _ _ hs =>
    obtain ⟨u,hu,rfl⟩ := hs
    exact ⟨_,hu.compl,rfl⟩

lemma ZK.sch_constr (hs : ZK s) : IsConstructible (sch s) := hs.sch_spec.1
lemma ZK.preimage_sch (hs : ZK s) : supp ⁻¹' sch s = s := hs.sch_spec.2

lemma sch_preimage_supp (hu : IsConstructible u) : sch (supp ⁻¹' u) = u :=
  supp_constructible_ext (zk_preimage_supp hu).sch_constr hu (zk_preimage_supp hu).preimage_sch

lemma sch_eq (hu : IsConstructible u) (e : supp ⁻¹' u = s) : sch s = u :=
  e ▸ sch_preimage_supp hu

@[simp] lemma sch_empty : sch (∅ : Set X) = ∅ := sch_eq .empty rfl
@[simp] lemma sch_univ : sch (univ : Set X) = univ := sch_eq .univ rfl

lemma sch_union (hs : ZK s) (ht : ZK t) : sch (s ∪ t) = sch s ∪ sch t :=
  sch_eq (hs.sch_constr.union ht.sch_constr) (by rw [preimage_union, hs.preimage_sch, ht.preimage_sch])

lemma sch_inter (hs : ZK s) (ht : ZK t) : sch (s ∩ t) = sch s ∩ sch t :=
  sch_eq (hs.sch_constr.inter ht.sch_constr) (by rw [preimage_inter, hs.preimage_sch, ht.preimage_sch])

lemma sch_sdiff (hs : ZK s) (ht : ZK t) : sch (s \ t) = sch s \ sch t :=
  sch_eq (hs.sch_constr.sdiff ht.sch_constr) (by rw [preimage_sdiff, hs.preimage_sch, ht.preimage_sch])

lemma sch_compl (hs : ZK s) : sch sᶜ = (sch s)ᶜ :=
  sch_eq hs.sch_constr.compl (by rw [preimage_compl, hs.preimage_sch])

lemma sch_subset_sch (hs : ZK s) (ht : ZK t) : sch s ⊆ sch t ↔ s ⊆ t := by
  rw [← preimage_supp_subset_iff hs.sch_constr ht.sch_constr, hs.preimage_sch, ht.preimage_sch]

@[simp] lemma sch_zcl : sch (zcl s) = schClosure s :=
  sch_eq (constr_closed isClosed_schClosure) preimage_schClosure

lemma ZC.sch_eq (hs : ZC s) : sch s = schClosure s := by
  conv_lhs => rw [← hs.zcl_eq]
  exact sch_zcl

lemma ZC.sch_closed (hs : ZC s) : IsClosed (sch s) := by
  rw [hs.sch_eq]
  exact isClosed_schClosure

lemma ZO.sch_open (hs : ZO s) : IsOpen (sch s) :=
  isClosed_compl_iff.mp ((sch_compl hs.zk) ▸ hs.compl.sch_closed)

lemma ZLC.sch_lc (hs : ZLC s) : IsLocallyClosed (sch s) := by
  obtain ⟨t,w,(ht : ZO t),(hw : ZC w),rfl⟩ := hs
  rw [sch_inter ht.zk hw.zk]
  exact ⟨_,_,ht.sch_open,hw.sch_closed,rfl⟩

lemma closure_sch (hs : ZK s) : closure (sch s) = schClosure s := by
  apply Subset.antisymm
  · refine closure_minimal ((preimage_supp_subset_iff hs.sch_constr
      (constr_closed isClosed_schClosure)).mp ?_) isClosed_schClosure
    rw [hs.preimage_sch, preimage_schClosure]
    exact subset_zcl
  · exact closure_mono (image_subset_iff.mpr hs.preimage_sch.symm.subset)

lemma irreducible_image_iff {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {f : T → U} (hf : IsInducing f) {s : Set T} : IsIrreducible (f '' s) ↔ IsIrreducible s := by
  refine ⟨fun hs => ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image f hf.continuous.continuousOn⟩
  rintro u v hu hv ⟨x,hx,hux⟩ ⟨y,hy,hvy⟩
  obtain ⟨u,hu',rfl⟩ := hf.isOpen_iff.mp hu
  obtain ⟨v,hv',rfl⟩ := hf.isOpen_iff.mp hv
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := hs.2 _ _ hu' hv' ⟨_,mem_image_of_mem f hx,hux⟩ ⟨_,mem_image_of_mem f hy,hvy⟩
  exact ⟨z,hz,h⟩

@[simp] lemma isIrreducible_schClosure : IsIrreducible (schClosure s) ↔ ZI s :=
  isIrreducible_iff_closure.trans (irreducible_image_iff supp_isEmbedding.isInducing)

lemma isIrreducible_sch (hs : ZK s) : IsIrreducible (sch s) ↔ ZI s := by
  rw [← isIrreducible_iff_closure, closure_sch hs, isIrreducible_schClosure]

/-! ## Morphisms -/

lemma sch_preimage (hf : Morph f) {t : Set Y} (ht : ZK t) :
    sch (f ⁻¹' t) = hf.arrow.hom ⁻¹' sch t := by
  apply sch_eq (hf.arrow.hom.isConstructible_preimage ht.sch_constr)
  ext x
  rw [mem_preimage, mem_preimage, hf.hom_supp]
  exact Set.ext_iff.mp ht.preimage_sch (f x)

lemma isClosed_supp_singleton (x : X) : IsClosed ({supp x} : Set _) :=
  show supp x ∈ closedPoints _ from by rw [← range_supp (X := X)]; exact mem_range_self _

lemma preimage_supp_image_sch (hf : Morph f) (hs : ZK s) :
    supp ⁻¹' (hf.arrow.hom '' sch s) = f '' s := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    have h := hf.arrow.hom.isConstructible_preimage (constr_closed (isClosed_supp_singleton y))
    obtain ⟨z,hz,he'⟩ := nonempty_preimage_supp (hs.sch_constr.inter h) ⟨x,hx,he⟩
    exact ⟨z,hs.preimage_sch.subset hz,supp_injective ((hf.hom_supp z).symm.trans he')⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hs.preimage_sch.symm.subset hx,hf.hom_supp _⟩

lemma ZK.image (hs : ZK s) (hf : Morph f) : ZK (f '' s) := by
  rw [← preimage_supp_image_sch hf hs]
  exact zk_preimage_supp (hf.arrow.hom.isConstructible_image hs.sch_constr)

lemma sch_image (hf : Morph f) (hs : ZK s) :
    sch (f '' s) = hf.arrow.hom '' sch s :=
  sch_eq (hf.arrow.hom.isConstructible_image hs.sch_constr) (preimage_supp_image_sch hf hs)

lemma sch_range (hf : Morph f) : sch (range f) = range hf.arrow.hom := by
  rw [← image_univ, sch_image hf zk_univ, sch_univ, image_univ]

lemma Morph.zk_range (hf : Morph f) : ZK (range f) := by
  rw [← image_univ]
  exact zk_univ.image hf

end OAI.AlgebraicGeometry.ZilberPink.AG
