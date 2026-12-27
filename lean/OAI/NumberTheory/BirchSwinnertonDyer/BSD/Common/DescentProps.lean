module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Descent of properties
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open MorphismProperty

abbrev fpqcMap : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

namespace GeoDescent

instance : DescendsAlong (monomorphisms Scheme) fpqcMap := by
  have : monomorphisms Scheme.{0} = (isomorphisms _).diagonal := by
    ext X Y f
    change Mono f ↔ IsIso (pullback.diagonal f)
    constructor
    · exact fun _ => inferInstance
    intro _
    have h : pullback.fst f f = pullback.snd f f := by
      rw [← cancel_epi (pullback.diagonal f), pullback.diagonal_fst, pullback.diagonal_snd]
    constructor
    intro Z u v e
    exact (pullback.lift_fst u v e).symm.trans
      ((congrArg (pullback.lift u v e ≫ ·) h).trans (pullback.lift_snd _ _ _))
  rw [this]
  infer_instance

instance : DescendsAlong @IsClosedImmersion fpqcMap := by
  have : (@IsClosedImmersion : MorphismProperty Scheme.{0}) =
      (@UniversallyClosed ⊓ @LocallyOfFiniteType ⊓ monomorphisms Scheme : MorphismProperty Scheme.{0}) := by
    ext X Y f
    change IsClosedImmersion f ↔ (UniversallyClosed f ∧ LocallyOfFiniteType f) ∧ Mono f
    rw [IsClosedImmersion.iff_isProper_and_mono]
    exact ⟨fun ⟨_,h⟩ => ⟨⟨inferInstance, inferInstance⟩, h⟩,
      fun ⟨⟨_,_⟩,h⟩ => ⟨.mk,h⟩⟩
  rw [this]
  infer_instance

instance : DescendsAlong @IsSeparated fpqcMap := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  infer_instance

instance : DescendsAlong @IsProper fpqcMap := by
  rw [isProper_eq]
  infer_instance

lemma quasiCompact_of_surj {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Surjective f] [QuasiCompact (f ≫ g)] : QuasiCompact g where
  isCompact_preimage U h k := by
    rw [← Set.image_preimage_eq (g ⁻¹' U) f.surjective]
    exact (QuasiCompact.isCompact_preimage (f := f ≫ g) U h k).image f.continuous

instance : DescendsAlong @QuasiCompact fpqcMap where
  of_isPullback {_ X Y Z a b f g} h hf ha := by
    have : QuasiCompact f := hf.2
    have : Surjective b := MorphismProperty.of_isPullback h hf.1.1
    have : QuasiCompact (b ≫ g) := by rw [← h.w]; infer_instance
    exact quasiCompact_of_surj b g

instance : DescendsAlong @QuasiSeparated fpqcMap := by
  rw [quasiSeparated_eq_diagonal_is_quasiCompact]
  infer_instance

variable {K : Type} [Field K]

lemma lift_field {X Z : Scheme.{0}} (f : X ⟶ Z) [Surjective f]
    (y : Spec (.of K) ⟶ Z) :
    ∃ (L : Type) (_ : Field L) (i : Spec (.of L) ⟶ Spec (.of K))
      (l : Spec (.of L) ⟶ X), i ≫ y = l ≫ f := by
  obtain ⟨p,-⟩ := (pullback.fst y f).surjective (IsLocalRing.closedPoint K)
  let t := (pullback y f).fromSpecResidueField p
  exact ⟨_, inferInstance, t ≫ pullback.fst _ _, t ≫ pullback.snd _ _,
    by rw [Category.assoc, Category.assoc, pullback.condition]⟩

lemma geo (P : ObjectProperty Scheme.{0})
    (hp : ∀ {K L} [Field K] [Field L] {W : Scheme} (s : W ⟶ Spec (.of K))
      (i : Spec (.of L) ⟶ Spec (.of K)), P (pullback s i) → P W) :
    DescendsAlong (geometrically P) (@Surjective) where
  of_isPullback {A X Y Z a b f g} h hf ha := by
    intro K _ y W t s w
    obtain ⟨L,_,i,l,e⟩ := lift_field f y
    apply hp s i
    have hbig := (IsPullback.of_hasPullback s i).flip.paste_vert w.flip
    rw [e] at hbig

    obtain ⟨r,hr,hr'⟩ := h.exists_lift (pullback.snd s i ≫ l) (pullback.fst s i ≫ t)
      ((Category.assoc _ _ _).trans hbig.w)
    rw [← hr'] at hbig
    exact ha l _ _ (IsPullback.of_bot hbig hr.symm h).flip

instance : DescendsAlong (@GeometricallyConnected) (@Surjective : MorphismProperty Scheme.{0}) := by
  rw [GeometricallyConnected.eq_geometrically]
  apply geo
  intro K L _ _ W s i h
  exact (pullback.fst s i).surjective.connectedSpace (pullback.fst s i).continuous

instance : DescendsAlong (@GeometricallyIrreducible) (@Surjective : MorphismProperty Scheme.{0}) := by
  rw [GeometricallyIrreducible.eq_geometrically]
  apply geo
  intro K L _ _ W s i h
  exact (pullback.fst s i).surjective.irreducibleSpace (pullback.fst s i).continuous

instance : DescendsAlong (@GeometricallyReduced) (@Surjective : MorphismProperty Scheme.{0}) := by
  rw [GeometricallyReduced.eq_geometrically]
  apply geo
  intro K L _ _ W s i h
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst s i)

instance : DescendsAlong (@GeometricallyIntegral) (@Surjective : MorphismProperty Scheme.{0}) := by
  rw [GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible]
  infer_instance

lemma of_surjective (P : MorphismProperty Scheme.{0}) [P.DescendsAlong (@Surjective)] :
    P.DescendsAlong fpqcMap :=
  DescendsAlong.of_le (Q := @Surjective) fun _ _ _ h => h.1.1

instance : DescendsAlong (@GeometricallyConnected) fpqcMap := of_surjective _
instance : DescendsAlong (@GeometricallyReduced) fpqcMap := of_surjective _
instance : DescendsAlong (@GeometricallyIrreducible) fpqcMap := of_surjective _
instance : DescendsAlong (@GeometricallyIntegral) fpqcMap := of_surjective _

end GeoDescent

variable {K L : Type} [Field K] [Field L]

lemma fpqc_spMap_iff (a : R →+* S) : fpqcMap (spMap a) ↔ a.FaithfullyFlat := by
  have e : Flat (spMap a) ∧ Surjective (spMap a) ↔ a.FaithfullyFlat :=
    flat_and_surjective_SpecMap_iff (CommRingCat.ofHom a)
  rw [← e]
  exact ⟨fun h => ⟨h.1.2, h.1.1⟩, fun h => ⟨⟨h.2,h.1⟩, inferInstance⟩⟩

lemma ff_field (a : K →+* L) : a.FaithfullyFlat :=
  (fpqc_spMap_iff a).mp ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

namespace Sch

variable {X Y : Sch R} {a : R →+* S}

lemma fpqc_bcProj (X : Sch R) (ha : a.FaithfullyFlat) :
    fpqcMap (X.bcProj a) :=
  fpqcMap.of_isPullback (X.isPullback_bc a).flip ((fpqc_spMap_iff a).mpr ha)

lemma descend_hom (P : MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
    (ha : a.FaithfullyFlat) (h : P (X.bc a).scheme.hom) : P X.scheme.hom :=
  of_isPullback_of_descendsAlong (X.isPullback_bc a).flip ((fpqc_spMap_iff a).mpr ha) h

lemma descend_left (P : MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
    (ha : a.FaithfullyFlat) (u : X ⟶ Y) (h : P (u.bc a).scheme.left) : P u.scheme.left :=
  of_isPullback_of_descendsAlong (isPullback_bcProj u a) (Y.fpqc_bcProj ha) h

lemma isIso_of_bc_ff (ha : a.FaithfullyFlat) (u : X ⟶ Y) [IsIso (u.bc a)] : IsIso u :=
  (isIso_scheme_iff u).mp (descend_left (isomorphisms _) ha u
    ((isIso_scheme_iff _).mpr inferInstance))

lemma isIso_of_bc {X Y : Sch K} (u : X ⟶ Y) (a : K →+* L) [IsIso (u.bc a)] : IsIso u :=
  isIso_of_bc_ff (ff_field a) u

end Sch

namespace GS

variable {X Y : GS R} {a : R →+* S}

lemma descend_left (P : MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
    (ha : a.FaithfullyFlat) (u : X ⟶ Y) (h : P (u.bc a).scheme.left) : P u.scheme.left :=
  Sch.descend_left P ha u.space h

lemma isIso_of_bc_ff (ha : a.FaithfullyFlat) (u : X ⟶ Y) [IsIso (u.bc a)] : IsIso u :=
  (isIso_scheme_iff u).mp (descend_left (isomorphisms _) ha u
    ((isIso_scheme_iff _).mpr inferInstance))

lemma isIso_of_bc {X Y : GS K} (u : X ⟶ Y) (a : K →+* L) [IsIso (u.bc a)] : IsIso u :=
  isIso_of_bc_ff (ff_field a) u

lemma IsSmooth.of_bc_ff (X : GS R) (ha : a.FaithfullyFlat) [(X.bc a).IsSmooth] :
    X.IsSmooth :=
  ⟨X.model, Sch.descend_hom (@Smooth) (X := X.space) ha
    (inferInstanceAs (Smooth (X.bc a).scheme.hom))⟩

lemma LocallyFiniteType.of_bc_ff (X : GS R) (ha : a.FaithfullyFlat) [(X.bc a).LocallyFiniteType] :
    X.LocallyFiniteType :=
  ⟨X.model, Sch.descend_hom (@LocallyOfFiniteType) (X := X.space) ha
    (inferInstanceAs (LocallyOfFiniteType (X.bc a).scheme.hom))⟩

lemma GeomConnected.of_bc_ff (X : GS R) (ha : a.FaithfullyFlat) [(X.bc a).GeomConnected] :
    X.GeomConnected :=
  ⟨X.model, Sch.descend_hom (@GeometricallyConnected) (X := X.space) ha
    (inferInstanceAs (GeometricallyConnected (X.bc a).scheme.hom))⟩

lemma Separated.of_bc_ff (X : GS R) (ha : a.FaithfullyFlat) [(X.bc a).Separated] :
    X.Separated :=
  ⟨X.model, Sch.descend_hom (@IsSeparated) (X := X.space) ha
    (inferInstanceAs (IsSeparated (X.bc a).scheme.hom))⟩

lemma FiniteType.of_bc_ff (X : GS R) (ha : a.FaithfullyFlat) [(X.bc a).FiniteType] :
    X.FiniteType := by
  have := LocallyFiniteType.of_bc_ff X ha
  exact ⟨X.model, inferInstance, Sch.descend_hom (@QuasiCompact) (X := X.space) ha
    (inferInstanceAs (QuasiCompact (X.bc a).scheme.hom))⟩

lemma IsSmooth.of_bc (X : GS K) (a : K →+* L) [(X.bc a).IsSmooth] :
    X.IsSmooth :=
  IsSmooth.of_bc_ff X (ff_field a)

lemma LocallyFiniteType.of_bc (X : GS K) (a : K →+* L) [(X.bc a).LocallyFiniteType] :
    X.LocallyFiniteType :=
  LocallyFiniteType.of_bc_ff X (ff_field a)

lemma GeomConnected.of_bc (X : GS K) (a : K →+* L) [(X.bc a).GeomConnected] :
    X.GeomConnected :=
  GeomConnected.of_bc_ff X (ff_field a)

lemma Separated.of_bc (X : GS K) (a : K →+* L) [(X.bc a).Separated] :
    X.Separated :=
  Separated.of_bc_ff X (ff_field a)

lemma FiniteType.of_bc (X : GS K) (a : K →+* L) [(X.bc a).FiniteType] :
    X.FiniteType :=
  FiniteType.of_bc_ff X (ff_field a)

lemma IsAV.of_bc (X : GS K) (a : K →+* L) [(X.bc a).IsAV] : X.IsAV := by
  have := IsSmooth.of_bc X a
  obtain ⟨_,hp,hg⟩ := IsAV.onModel (X.bc a) (X.bc a).model
  exact ⟨X.model, inferInstance,
    Sch.descend_hom (@IsProper) (X := X.space) (ff_field a) hp,
    Sch.descend_hom (@GeometricallyIntegral) (X := X.space) (ff_field a) hg⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
