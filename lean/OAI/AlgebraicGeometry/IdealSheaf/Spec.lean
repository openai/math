module

public import OAI.AlgebraicGeometry.Foundations.AffineStalk
public import OAI.AlgebraicGeometry.IdealSheaf.Operations

/-!
# Ideal sheaves on an affine scheme

`specEquiv` identifies ideal sheaves on `Spec R` with ideals of `R`.
Pullback and schematic image correspond to extension and contraction.
The correspondence computes stalks, radicals and supports.
-/

public section

noncomputable section

universe u

open CategoryTheory
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.AlgebraicGeometry.IdealSheaf

section Correspondence

variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

/-- Order- and semiring-isomorphism between ideal sheaves on `Spec R` and ideals of `R`. -/
def specEquiv : (Spec R).IdealSheafData ≃+*o Ideal R :=
  let f := (ΓSpecIso R).hom
  let e := (Ideal.relIsoOfBijective f.hom (ConcreteCategory.bijective_of_isIso f)).symm
  equivOfIsAffine.trans
    { e.toEquiv with
      map_mul' := Ideal.map_mul f.hom
      map_add' x y := Ideal.map_sup f.hom x y
      map_le_map_iff' := e.le_iff_le }

lemma specEquiv_apply (I : (Spec R).IdealSheafData) :
    specEquiv I = (I.ideal ⟨⊤, isAffineOpen_top _⟩).map (ΓSpecIso R).hom.hom := by rfl

lemma specEquiv_le_ker_iff (I : (Spec R).IdealSheafData) (g : R ⟶ S) :
    specEquiv I ≤ RingHom.ker g.hom ↔ I ≤ (Spec.map g).ker := by
  rw [specEquiv_apply, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    ← CommRingCat.hom_comp, ideal_le_ker_iff, IsAffineOpen.fromSpec_top,
    isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id_assoc]

lemma specEquiv_comap_le_ker_iff (I : X.IdealSheafData) (f : Spec R ⟶ X) (g : R ⟶ S) :
    specEquiv (I.comap f) ≤ RingHom.ker g.hom ↔ I ≤ (Spec.map g ≫ f).ker := by
  rw [specEquiv_le_ker_iff, ← le_map_iff_comap_le, map_ker]

private lemma eq_of_le_ker_iff {I J : Ideal R}
    (h : ∀ (T : CommRingCat.{u}) (g : R ⟶ T),
      I ≤ RingHom.ker g.hom ↔ J ≤ RingHom.ker g.hom) :
    I = J := by
  apply eq_of_forall_ge_iff
  intro K
  let g := CommRingCat.ofHom (Ideal.Quotient.mk K)
  rw [← show RingHom.ker g.hom = K from Ideal.mk_ker]
  exact h _ _

lemma specEquiv_comap_SpecMap (I : (Spec R).IdealSheafData) (f : R ⟶ S) :
    specEquiv (I.comap (Spec.map f)) = (specEquiv I).map f.hom := by
  refine eq_of_le_ker_iff fun T g ↦ ?_
  rw [specEquiv_comap_le_ker_iff, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    ← CommRingCat.hom_comp, specEquiv_le_ker_iff, Spec.map_comp]

lemma specEquiv_comap_fromSpec (I : X.IdealSheafData) (U : X.affineOpens) :
    specEquiv (I.comap U.property.fromSpec) = I.ideal U := by
  refine eq_of_le_ker_iff fun T g ↦ ?_
  rw [specEquiv_comap_le_ker_iff, ideal_le_ker_iff]

lemma specEquiv_comap_fromSpecStalk (I : X.IdealSheafData) (x : X) :
    specEquiv (I.comap (X.fromSpecStalk x)) = stalk I x := by
  refine eq_of_le_ker_iff fun T g ↦ ?_
  rw [specEquiv_comap_le_ker_iff, stalk_le_ker_iff]

lemma specEquiv_comap_isoSpec_inv [IsAffine X] (I : X.IdealSheafData) :
    specEquiv (I.comap X.isoSpec.inv) = I.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  rw [← specEquiv_comap_fromSpec, IsAffineOpen.fromSpec_top]

lemma specEquiv_map_SpecMap (I : (Spec S).IdealSheafData) (f : R ⟶ S) :
    specEquiv (I.map (Spec.map f)) = (specEquiv I).comap f.hom := by
  refine eq_of_forall_le_iff fun J ↦ ?_
  obtain ⟨J, rfl⟩ := EquivLike.surjective specEquiv J
  rw [map_le_map_iff, le_map_iff_comap_le, ← Ideal.map_le_iff_le_comap,
    ← specEquiv_comap_SpecMap, map_le_map_iff]

lemma specEquiv_ker_SpecMap (f : R ⟶ S) :
    specEquiv (Spec.map f).ker = RingHom.ker f.hom := by
  rw [← map_bot, specEquiv_map_SpecMap, RingHom.ker_eq_comap_bot]
  simp

lemma specEquiv_comap_of_isLocalRing [IsLocalRing R] (I : X.IdealSheafData)
    (f : Spec R ⟶ X) :
    specEquiv (I.comap f) =
      (stalk I (f (IsLocalRing.closedPoint R))).map (stalkClosedPointTo f).hom := by
  conv_lhs => rw [← Spec_stalkClosedPointTo_fromSpecStalk f]
  rw [comap_comp, specEquiv_comap_SpecMap, specEquiv_comap_fromSpecStalk]

lemma stalk_Spec (I : (Spec R).IdealSheafData) (x : Spec R) :
    stalk I x = (specEquiv I).map
      ((ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial).hom := by
  rw [← specEquiv_comap_fromSpecStalk, Spec.fromSpecStalk_eq, specEquiv_comap_SpecMap]

lemma mem_support_Spec (I : (Spec R).IdealSheafData) (x : Spec R) :
    x ∈ I.support ↔ specEquiv I ≤ x.asIdeal := by
  let g := (ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial
  have h : Spec.map g (IsLocalRing.closedPoint _) = x := by
    rw [← Spec.fromSpecStalk_eq]
    exact fromSpecStalk_closedPoint
  have h' : Ideal.comap g.hom (IsLocalRing.maximalIdeal _) = x.asIdeal :=
    congrArg (fun y : Spec R ↦ y.asIdeal) h
  rw [mem_support_iff_stalk, stalk_Spec, ← h', ← Ideal.map_le_iff_le_comap]
  exact ⟨IsLocalRing.le_maximalIdeal, fun h'' ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h''⟩

lemma coe_support_Spec (I : (Spec R).IdealSheafData) :
    (I.support : Set (Spec R)) = PrimeSpectrum.zeroLocus (specEquiv I) := by
  ext x
  exact mem_support_Spec I x

lemma specEquiv_vanishingIdeal (Z : TopologicalSpace.Closeds (Spec R)) :
    specEquiv (vanishingIdeal Z) = PrimeSpectrum.vanishingIdeal (R := R) (Z : Set (Spec R)) := by
  refine eq_of_forall_le_iff fun J ↦ ?_
  obtain ⟨I, rfl⟩ := EquivLike.surjective specEquiv J
  erw [map_le_map_iff, ← le_support_iff_le_vanishingIdeal,
    ← PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal, ← coe_support_Spec]
  rfl

lemma specEquiv_radical (I : (Spec R).IdealSheafData) :
    specEquiv I.radical = (specEquiv I).radical := by
  rw [← vanishingIdeal_support, specEquiv_vanishingIdeal, coe_support_Spec]
  exact PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical _

lemma exists_iso_SpecQuotient (I : (Spec R).IdealSheafData) (J : Ideal R)
    (h : specEquiv I = J) :
    ∃ e : Spec (.of (R ⧸ J)) ≅ I.subscheme,
      e.hom ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  let g : R ⟶ .of (R ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have : IsClosedImmersion (Spec.map g) :=
    IsClosedImmersion.spec_of_surjective g Ideal.Quotient.mk_surjective
  have hk : I.subschemeι.ker = (Spec.map g).ker := by
    rw [ker_subschemeι]
    apply EquivLike.injective specEquiv
    rw [h, specEquiv_ker_SpecMap]
    exact Ideal.mk_ker.symm
  have := IsClosedImmersion.isIso_lift _ _ hk
  exact ⟨asIso (IsClosedImmersion.lift _ _ hk.le), IsClosedImmersion.lift_fac _ _ _⟩

end Correspondence

section Stalks

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

lemma stalk_comap_affineBase (I : (Spec R).IdealSheafData) (f : X ⟶ Spec R) (x : X) :
    stalk (I.comap f) x = (specEquiv I).map (Foundations.baseStalk f x) := by
  rw [← specEquiv_comap_fromSpecStalk, ← comap_comp, ← (Foundations.specMap_baseStalk f),
    specEquiv_comap_SpecMap]
  rfl

lemma stalk_comap_specEquiv_symm (I : Ideal R) (f : X ⟶ Spec R) (x : X) :
    stalk ((specEquiv.symm I).comap f) x = I.map (Foundations.baseStalk f x) := by
  simp [stalk_comap_affineBase]

lemma mem_specEquiv_map_iff (I : X.IdealSheafData) (f : X ⟶ Spec R) (a : R) :
    a ∈ specEquiv (I.map f) ↔ ∀ x : X, Foundations.baseStalk f x a ∈ stalk I x := by
  rw [← Ideal.span_singleton_le_iff_mem]
  have e (J : Ideal R) : J ≤ specEquiv (I.map f) ↔ specEquiv.symm J ≤ I.map f := by
    rw [← map_le_map_iff specEquiv, specEquiv.apply_symm_apply]
  rw [e, le_map_iff_comap_le, le_iff_stalk_le]
  simp [stalk_comap_specEquiv_symm, Ideal.map_span]

end Stalks

end OAI.AlgebraicGeometry.IdealSheaf
