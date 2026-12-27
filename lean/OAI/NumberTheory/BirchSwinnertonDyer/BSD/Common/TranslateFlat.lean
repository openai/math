module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GenericFree.GenericFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate

/-!
# Translation, smoothness, and flatness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


variable {K : Type} [Field K]

namespace GenericFree

open scoped TensorProduct

variable {X Y : Scheme.{0}}

def FlatOpen (f : X ⟶ Y) (x : X) : Prop :=
  ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧ Flat (i ≫ f)


variable [IsDomain R]

lemma flatOpen_alg [Algebra R S] [Algebra.FiniteType R S] :
    ∃ r : R, r ≠ 0 ∧ ∀ x : Spec (.of S),
      spMap (algebraMap R S) x ∈ PrimeSpectrum.basicOpen r →
      FlatOpen (spMap (algebraMap R S)) x := by
  obtain ⟨r, hr, h⟩ := exists_free R S
  let A := Localization.Away r
  let : Algebra S (A ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have := IsLocalization.Away.tensorRight (S := S) r A
  have := h A
  have : Module.Flat R (A ⊗[R] S) := Module.Flat.trans R A _
  refine ⟨r, hr, fun x hx ↦ ⟨_, spMap (algebraMap S (A ⊗[R] S)),
    IsOpenImmersion.of_isLocalization (algebraMap R S r), ?_, ?_⟩⟩
  · exact (PrimeSpectrum.localization_away_comap_range (A ⊗[R] S)
      (algebraMap R S r)).symm ▸ hx
  rw [← spMap_comp, ← IsScalarTower.algebraMap_eq]
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr this)


lemma flatOpen_Spec {A : CommRingCat} (f : Spec A ⟶ Spec (.of R)) [LocallyOfFiniteType f] :
    ∃ r : R, r ≠ 0 ∧ ∀ x, f x ∈ PrimeSpectrum.basicOpen r → FlatOpen f x := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := a)).mp inferInstance
  algebraize [a.hom]
  exact flatOpen_alg (S := A)

lemma flatOpen (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ r : R, r ≠ 0 ∧ ∀ x, f x ∈ PrimeSpectrum.basicOpen r → FlatOpen f x := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun i ↦ (X.affineCover.f i).isOpenEmbedding.isOpen_range)
    (fun x _ ↦ Set.mem_iUnion.mpr (X.affineCover.exists_eq x))
  choose r hr h using fun i ↦
    @flatOpen_Spec R _ _ _ (X.affineCover.f i ≫ f)
      (inferInstanceAs (LocallyOfFiniteType (X.affineCover.f i ≫ f)))
  refine ⟨_, Finset.prod_ne_zero_iff (s := s) |>.mpr (fun i _ ↦ hr i), fun x hx ↦ ?_⟩
  obtain ⟨i, hi, y, rfl⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨Z,j,ho,⟨z,rfl⟩,hj⟩ := h i y (fun hi' ↦ hx (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hi) hi'))
  change Z ⟶ X.affineCover.X i at j
  change IsOpenImmersion j at ho
  exact ⟨_, j ≫ X.affineCover.f i, inferInstance, ⟨z,rfl⟩, by rwa [Category.assoc]⟩

lemma exists_flat_open (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsDominant f]
    (s : Y ⟶ Spec (.of K)) [Smooth s] [Nonempty Y] :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), Nonempty Z ∧ IsOpenImmersion i ∧ Flat (i ≫ f) := by
  obtain ⟨A,_,j,_, -, _, -⟩ := SmoothIntegral.normalChart s (Classical.arbitrary Y)
  obtain ⟨a, ha, h⟩ := flatOpen (pullback.snd f j)
  let U : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen a
  obtain ⟨x, y, hy, he⟩ := f.denseRange.exists_mem_open (j.isOpenEmbedding.isOpenMap U U.2)
    (Set.Nonempty.image _ ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum A),ha⟩)
  obtain ⟨z,rfl⟩ := (IsOpenImmersion.range_pullbackFst j f).ge (show f x ∈ Set.range j from ⟨y,he⟩)
  have : y = pullback.snd f j z := j.isOpenEmbedding.injective
    (he.trans (congr(($(pullback.condition (f := f) (g := j))) z)))
  subst y
  obtain ⟨W,i,_,⟨w,-⟩,_⟩ := h z hy
  exact ⟨W, i ≫ pullback.fst f j, ⟨w⟩, inferInstance, by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    infer_instance⟩

end GenericFree


lemma Sch.exists_support_specializes [IsAlgClosed K] (X : Sch K)
    [LocallyOfFiniteType X.scheme.hom] (x : X.scheme.left) :
    ∃ y : X.pts K, x ⤳ X.support y := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  obtain ⟨z, hz, h⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  rw [← Sch.range_support] at h
  obtain ⟨y,rfl⟩ := h
  exact ⟨y, specializes_iff_mem_closure.mpr hz⟩

namespace GS

variable (G : GS K)

instance translate_isIso (G : GS R) (y : G.pts R) : IsIso (G.translate y).scheme.left :=
  (Sch.isIso_scheme_iff _).mpr inferInstance

lemma field_nonempty : Nonempty G.scheme.left :=
  ⟨G.space.support (0 : G.pts K)⟩

lemma translate_scheme (y x : G.pts K) :
    (G.translate y).scheme.left (G.space.support x) = G.space.support (x + y) := by
  rw [← Sch.support_app, G.translate_app]
  congr 2
  exact G.map_id y


section

variable [IsAlgClosed K] [G.LocallyFiniteType] {Z : Scheme.{0}}

lemma exists_translate_range (i : Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
    (x : G.scheme.left) :
    ∃ y : G.pts K, x ∈ Set.range (i ≫ (G.translate y).scheme.left) := by
  obtain ⟨z,hz⟩ := G.space.exists_support_specializes x
  obtain ⟨w,p,h⟩ := DenseRange.exists_mem_open Sch.dense_support
    i.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  change G.pts K at z w
  refine ⟨z-w, hz.mem_open (i ≫ _).isOpenEmbedding.isOpen_range ⟨p, ?_⟩⟩
  change (G.translate _).scheme.left (i p) = _
  rw [h, translate_scheme, add_sub_cancel]

lemma prop_translates (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    {Y : Scheme.{0}} (f : G.scheme.left ⟶ Y)
    (i : Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
    (h : ∀ y, P (i ≫ (G.translate y).scheme.left ≫ f)) : P f := by
  refine (IsZariskiLocalAtSource.iff_of_openCover
    (.mkOfCovers _ _ _ (G.exists_translate_range i))).mpr (fun y ↦ ?_)
  change P ((i ≫ _) ≫ _)
  rw [Category.assoc]
  exact h y


lemma prop_of_open {H : GS K} (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (u : G ⟶ H)
    (i : Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
    (h : P (i ≫ u.scheme.left)) : P u.scheme.left := by
  apply G.prop_translates P _ i
  intro y
  have e := congrArg Sch.NatHom.scheme (G.translate_comp u y)
  rw [Sch.scheme_comp, Sch.scheme_comp] at e
  rw [show _ ≫ u.scheme.left = u.scheme.left ≫ _ from congrArg Over.Hom.left e,
    ← Category.assoc, P.cancel_right_of_respectsIso]
  exact h

lemma isSmooth_ac [AlgebraicGeometry.IsReduced G.scheme.left] : G.IsSmooth := by
  have := G.field_nonempty
  let U := G.scheme.hom.smoothLocus
  have : Nonempty U := G.scheme.hom.dense_smoothLocus_of_perfectField.nonempty.to_subtype
  refine ⟨G.model, G.prop_translates (@Smooth) G.scheme.hom U.ι (fun y ↦ ?_)⟩
  rw [Over.w, ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.prop

end

lemma isSmooth_of_geomReduced [G.LocallyFiniteType] [GeometricallyReduced G.scheme.hom] :
    G.IsSmooth := by
  let a := algebraMap K (AlgebraicClosure K)
  have : AlgebraicGeometry.IsReduced (G.bc a).scheme.left :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (G.space.isPullback_bc a)
  have := (G.bc a).isSmooth_ac
  exact IsSmooth.of_bc G a

variable {G} {H : GS K} (u : G ⟶ H) [G.LocallyFiniteType]


lemma NatHom.lft : LocallyOfFiniteType u.scheme.left :=
  have : LocallyOfFiniteType (u.scheme.left ≫ H.scheme.hom) := by rw [Over.w]; infer_instance
  locallyOfFiniteType_of_comp _ H.scheme.hom

lemma NatHom.lfp [H.LocallyFiniteType] : LocallyOfFinitePresentation u.scheme.left :=
  have := LocallyOfFiniteType.isLocallyNoetherian H.scheme.hom
  have := u.lft
  inferInstance

lemma surjective_of_dom_open_ac [IsAlgClosed K] [H.LocallyFiniteType]
    [IsDominant u.scheme.left] (ho : IsOpen (Set.range u.scheme.left)) :
    Surjective u.scheme.left := by
  have := u.lft
  constructor
  intro p
  obtain ⟨y, hy⟩ := H.space.exists_support_specializes p
  change H.pts K at y
  apply hy.mem_open ho
  have ho' := ho.preimage (H.translate y).scheme.left.continuous
  have := G.field_nonempty
  obtain ⟨x,hx⟩ := DenseRange.exists_mem_open Sch.dense_support
    (ho'.preimage u.scheme.left.continuous)
    (u.scheme.left.denseRange.exists_mem_open ho'
      ((Set.range_nonempty _).preimage (H.translate y).scheme.left.surjective))
  change G.pts K at x
  change (H.translate y).scheme.left (u.space.scheme.left (G.space.support x)) ∈ Set.range u.scheme.left at hx
  rw [← Sch.support_app u.space, translate_scheme] at hx
  obtain ⟨w,hw⟩ := (Sch.range_app_ac u.space _).mpr hx
  change G.pts K at w
  change u.onPts K w = u.onPts K x + y at hw
  refine (Sch.range_app_ac u.space y).mp ⟨w-x, ?_⟩
  change u.onPts K _ = y
  rw [map_sub, hw, add_sub_cancel_left]


lemma flat_surj_ac [IsAlgClosed K] [H.IsSmooth] [IsDominant u.scheme.left]
    [QuasiCompact u.scheme.left] : Flat u.scheme.left ∧ Surjective u.scheme.left := by
  have := H.field_nonempty
  have := u.lfp
  obtain ⟨Z,i,_,_,h⟩ := GenericFree.exists_flat_open u.scheme.left H.scheme.hom
  have : Flat u.scheme.left := G.prop_of_open (@Flat) u i h
  exact ⟨this, surjective_of_dom_open_ac u u.scheme.left.isOpenMap.isOpen_range⟩


end GS

instance : MorphismProperty.DescendsAlong (@Flat) fpqcMap := by
  apply HasRingHomProperty.descendsAlong_flat
  refine .mk _ RingHom.Flat.respectsIso (fun R S T _ _ _ _ _ h h' ↦ ?_)
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact Module.Flat.of_flat_tensorProduct _ _ S

lemma Sch.noetherian_ft (X : Sch R) [IsNoetherianRing R]
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom] :
    AlgebraicGeometry.IsNoetherian X.scheme.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  exact ⟨⟩

lemma Sch.sd_bc {X Y : Sch K} (u : X ⟶ Y) [IsSchemeTheoreticallyDominant u.scheme.left]
    [QuasiCompact u.scheme.left] {L : Type} [Field L] (a : K →+* L) :
    IsSchemeTheoreticallyDominant (u.bc a).scheme.left := by
  have : Flat (Y.bcProj a) := (Y.fpqc_bcProj (ff_field a)).1.2
  exact .of_isPullback (isPullback_bcProj u a).flip

namespace GS

variable {G H : GS K} (u : G ⟶ H)

lemma flat_surj_dom_qc [G.LocallyFiniteType] [H.IsSmooth] [IsDominant u.scheme.left]
    [QuasiCompact u.scheme.left] : Flat u.scheme.left ∧ Surjective u.scheme.left := by
  let a := algebraMap K (AlgebraicClosure K)
  have := SmoothIntegral.reduced H.scheme.hom
  have := IsSchemeTheoreticallyDominant.of_isDominant u.scheme.left
  have : QuasiCompact (u.bc a).scheme.left := prop_bc (@QuasiCompact) u inferInstance a
  have : IsSchemeTheoreticallyDominant (u.bc a).scheme.left := Sch.sd_bc u.space a
  obtain ⟨h,h'⟩ := flat_surj_ac (u.bc a)
  exact ⟨descend_left (@Flat) (ff_field a) u h,
    descend_left (@Surjective) (ff_field a) u h'⟩


lemma NatHom.quasiCompact {G H : GS R} (u : G ⟶ H) [IsNoetherianRing R] [G.FiniteType] :
    QuasiCompact u.scheme.left :=
  have := G.space.noetherian_ft
  inferInstance

lemma flat_surj_dom [G.FiniteType] [H.IsSmooth] [IsDominant u.scheme.left] :
    Flat u.scheme.left ∧ Surjective u.scheme.left :=
  have := u.quasiCompact
  flat_surj_dom_qc u

lemma surjective_flat [H.IsSmooth] [H.GeomConnected] [G.LocallyFiniteType]
    [Flat u.scheme.left] : Surjective u.scheme.left := by
  let a := algebraMap K (AlgebraicClosure K)
  apply descend_left (@Surjective) (ff_field a) u
  have := (G.bc a).field_nonempty
  have := (H.bc a).integral_of_smooth_conn
  have := (u.bc a).lfp
  have : Flat (u.bc a).scheme.left := prop_bc (@Flat) u inferInstance a
  have ho := (u.bc a).scheme.left.isOpenMap.isOpen_range
  have : IsDominant (u.bc a).scheme.left := ⟨ho.dense (Set.range_nonempty _)⟩
  exact surjective_of_dom_open_ac _ ho

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
