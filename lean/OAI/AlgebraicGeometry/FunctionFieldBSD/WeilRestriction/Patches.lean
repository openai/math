module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Window
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Card

/-! Finite affine windows simultaneously covering pairs of points. -/

open _root_.AlgebraicGeometry CategoryTheory Limits
open scoped ENat

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Res

/-- Compactness of a Cartesian power: from an indexed family covering every finite
subset, get a finite subfamily still covering every subset of size ≤ n. -/
private lemma finite_windows {Z : Type} [TopologicalSpace Z] {s : Set Z}
    (hs : IsCompact s) (n : ℕ)
    {I : Type} (W : I → Set Z) (hW : ∀ i, IsOpen (W i))
    (h : ∀ z : Finset Z, ↑z ⊆ s → ∃ i, ↑z ⊆ W i) :
    ∃ t : Finset I, ∀ z : Set Z, z ⊆ s → z.encard ≤ n → ∃ i ∈ t, z ⊆ W i := by
  classical
  have : IsCompact {f : Fin n → Z | ∀ i, f i ∈ s} :=
    isCompact_pi_infinite (fun _ => hs)
  obtain ⟨t, ht⟩ := this.elim_finite_subcover (fun i => ⋂ j, (fun f => f j) ⁻¹' W i)
    (fun i => isOpen_iInter_of_finite fun _ => (hW i).preimage (continuous_apply _))
    (by
      intro f hf
      simpa [Set.range_subset_iff] using h (Finset.univ.image f) (by simpa [Set.range_subset_iff] using hf))
  obtain ⟨b, -⟩ := h ∅ (by simp)
  refine ⟨insert b t, fun z hz he => ?_⟩
  rcases z.eq_empty_or_nonempty with rfl|hn
  · exact ⟨b, by simp, Set.empty_subset _⟩
  have : Nonempty z := hn.to_subtype
  let := (Set.finite_of_encard_le_coe he).fintype
  obtain ⟨g, hg⟩ : ∃ g : Fin n → z, Function.Surjective g := by
    obtain ⟨e⟩ : Nonempty (z ↪ Fin n) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Set.encard, ENat.card_eq_coe_fintype_card] at he
      rw [Fintype.card_fin]
      exact_mod_cast he
    exact ⟨_, (Function.leftInverse_invFun e.injective).surjective⟩
  have e := ht (show (fun i => (g i).1) ∈ _ from fun i => hz (g i).2)
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, exists_prop] at e
  obtain ⟨i, hi, hgi⟩ := e
  have all : ∀ x : z, x.val ∈ W i := hg.forall.mpr hgi
  exact ⟨i, Finset.mem_insert_of_mem hi, fun x hx => all ⟨x,hx⟩⟩

variable {X Y Z T : Scheme.{0}} {f : Y ⟶ X} {p : Z ⟶ Y}

public structure Patch (f : Y ⟶ X) (p : Z ⟶ Y) where
  V : X.Opens
  W : Z.Opens
  base_aff : IsAffineOpen V
  aff : IsAffineOpen W
  sub : W ≤ p ⁻¹ᵁ f ⁻¹ᵁ V

private lemma windows_qp (p : Z ⟶ Y) [IsQuasiProjective p] [QuasiCompact p]
    {U : Y.Opens} (hU : IsAffineOpen U) (n : ℕ) :
    ∃ t : Finset {W : Z.Opens // IsAffineOpen W ∧ W ≤ p ⁻¹ᵁ U},
      ∀ z : Set Z, z ⊆ ↑(p ⁻¹ᵁ U) → z.encard ≤ n → ∃ i ∈ t, z ⊆ i.val := by
  let O := p ⁻¹ᵁ U
  have : IsAffine U := hU
  classical
  have : IsQuasiProjective (p ∣_ U) :=
    MorphismProperty.of_isPullback (P := @IsQuasiProjective)
      (isPullback_morphismRestrict p U).flip inferInstance
  have hC : Scheme.CommonAffine O := IsQuasiProjective.commonAffine (p ∣_ U)
  apply finite_windows (p.isCompact_preimage hU.isCompact) _ _ (fun i => i.1.isOpen)
  intro z hz
  let s : Finset (O : Scheme) := z.subtype (· ∈ O)
  obtain ⟨V, hV, h⟩ := hC s
  refine ⟨⟨O.ι ''ᵁ V, hV.image_of_isOpenImmersion _, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · intro x hx; exact ⟨⟨x, hz hx⟩, h (Finset.mem_subtype.mpr hx), rfl⟩

variable [IsFinite f]

private def Probe.spot (x : Probe f p T) (t : T) : Set Z :=
  x.hom '' ((pullback.fst x.t f) ⁻¹' {t})

private lemma mem_spot (x : Probe f p T) (t : T) (V : X.Opens) (W : Z.Opens) :
    t ∈ (window f p V W).locus x ↔ x.t t ∈ V ∧ x.spot t ⊆ W := by
  rw [mem_window, Probe.bad, Probe.spot, Set.image_subset_iff]
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff,
    Set.subset_def, Set.mem_singleton_iff]
  refine and_congr_right fun _ => ?_
  rw [not_exists]
  exact forall_congr' fun _ => by tauto

omit [IsFinite f] in
private lemma spot_subset (x : Probe f p T) (t : T) (V : X.Opens)
    (h : x.t t ∈ V) : x.spot t ⊆ ↑(p ⁻¹ᵁ f ⁻¹ᵁ V) := by
  rintro _ ⟨u, (rfl : _ = t), rfl⟩
  change ((x.hom ≫ p) ≫ f) u ∈ V
  rw [x.over, ← pullback.condition]
  exact h

private lemma spot_card [Flat f] (x : Probe f p T) (t : T) {n : ℕ}
    (hn : ∀ v, f.finrank v ≤ n) : (x.spot t).encard ≤ n := by
  refine (Set.encard_image_le ..).trans ((Scheme.Hom.encard_fiber_le_finrank _ _).trans ?_)
  rw [Scheme.Hom.finrank_pullback_fst]
  exact_mod_cast hn _

public theorem finite_patches [AlgebraicGeometry.IsNoetherian X]
    (f : Y ⟶ X) (p : Z ⟶ Y) [IsFinite f] [Flat f] [IsQuasiProjective p] [QuasiCompact p] :
    ∃ s : Finset (Patch f p), ∀ {T : Scheme.{0}} (x : Probe f p T) (t t' : T),
      x.t t = x.t t' → ∃ i ∈ s, t ∈ (window f p i.V i.W).locus x ∧
        t' ∈ (window f p i.V i.W).locus x := by
  classical
  obtain ⟨b, hb⟩ := isCompact_univ.elim_finite_subcover
    (fun i : {V : X.Opens // IsAffineOpen V} => (i.val : Set X)) (fun i => i.val.isOpen)
    (fun t _ => by
      obtain ⟨U,h,a,-⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := t) trivial
      exact Set.mem_iUnion.mpr ⟨⟨U,h⟩,a⟩)
  have : LocallyOfFinitePresentation f := by infer_instance
  obtain ⟨n, hn'⟩ := (isCompact_range f.isLocallyConstant_finrank.continuous).finite_of_discrete.bddAbove
  have hn (v) : f.finrank v ≤ n := hn' ⟨v,rfl⟩
  choose S hS using fun i : {V : X.Opens // IsAffineOpen V} =>
    windows_qp p (i.2.preimage f) (n+n)
  refine ⟨b.biUnion fun i => (S i).image fun j => ⟨i.1,j.1,i.2,j.2.1,j.2.2⟩, ?_⟩
  intro T x t t' e
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hb (Set.mem_univ (x.t t)))
  have h' : x.t t' ∈ i.1 := e ▸ h
  obtain ⟨j,hj,l⟩ := hS i (x.spot t ∪ x.spot t')
    (Set.union_subset (spot_subset _ _ _ h) (spot_subset _ _ _ h'))
    (by rw [Nat.cast_add]
        exact (Set.encard_union_le ..).trans
          (add_le_add (spot_card _ _ hn) (spot_card _ _ hn)))
  exact ⟨_, Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hj⟩,
    (mem_spot ..).mpr ⟨h, Set.subset_union_left.trans l⟩,
    (mem_spot ..).mpr ⟨h', Set.subset_union_right.trans l⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Res
