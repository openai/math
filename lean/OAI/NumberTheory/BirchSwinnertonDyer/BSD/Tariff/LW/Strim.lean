module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NormalLoc

/-!
# Normal strata
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory BSDSpec.Moon

variable {X : Scheme.{0}}

/-- κ(x) is the fraction field of a domain T if it injects
into κ(x) and we have a factorization through Spec T. -/
theorem residue_frac (x : X) (T : Type) [CommRing T] [IsDomain T]
    [Algebra T (X.residueField x)] (j : Spec (.of T) ⟶ X)
    (h : Function.Injective (algebraMap T (X.residueField x)))
    (e : Spec.map (CommRingCat.ofHom (algebraMap T (X.residueField x))) ≫ j =
      X.fromSpecResidueField x) :
    IsFractionRing T (X.residueField x) := by
  let p := CommRingCat.ofHom (show FractionRing T →+* X.residueField x from
    IsFractionRing.lift h)
  let a := CommRingCat.ofHom (algebraMap T (FractionRing T))
  have e' : Spec.map p ≫ Spec.map a ≫ j = X.fromSpecResidueField x := by
    rw [← Spec.map_comp_assoc, ← e]
    congr 2
    ext t
    exact IsFractionRing.lift_algebraMap (K := FractionRing T) h t
  obtain ⟨⟨y, b⟩, hb⟩ := (Scheme.SpecToEquivOfField (FractionRing T) X).symm.surjective
    (Spec.map a ≫ j)
  change Spec.map b ≫ X.fromSpecResidueField y = _ at hb
  rw [← hb, ← Spec.map_comp_assoc] at e'
  have : y = x := by
    have := congrArg (fun f : Spec (X.residueField x) ⟶ X => f default) e'
    simpa using this
  subst y
  have bp : b ≫ p = 𝟙 _ := Spec.map_inj.mp ((cancel_mono (X.fromSpecResidueField x)).mp
    (by rw [e', Spec.map_id]; exact (Category.id_comp _).symm))
  let i : FractionRing T →ₐ[T] X.residueField x :=
    ⟨p.hom, fun t => IsFractionRing.lift_algebraMap (K := FractionRing T) h t⟩
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective i
    ⟨i.injective, fun z => ⟨b.hom z, congrArg (fun f => f.hom z) bp⟩⟩)

private theorem refine_ring (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (k : Type) [Field k] (r : R →+* k) :
    ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (g : T →+* k),
      IsIntegrallyClosed T ∧ g.comp a = r ∧ Function.Injective g ∧
      Algebra.FiniteType ℤ T ∧ IsImmersion (Spec.map (CommRingCat.ofHom a)) := by
  let A := r.range
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.of_surjective
    r.rangeRestrict.toIntAlgHom r.rangeRestrict_surjective
  obtain ⟨s, hs, _⟩ := Common.normal_loc A
  let T := Localization.Away s
  have hi : Function.Injective A.subtype := Subtype.val_injective
  have h : IsUnit (A.subtype s) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr hs)
  let g : T →+* k := IsLocalization.Away.lift s h
  refine ⟨T, _, (algebraMap A T).comp r.rangeRestrict, g, inferInstance,
    RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := T) s h (r.rangeRestrict x)), ?_, ?_, ?_⟩
  · dsimp [g, IsLocalization.Away.lift]
    apply (IsLocalization.lift_injective_iff _).mpr
    exact fun x y => ⟨fun e => by
      rw [← IsLocalization.Away.lift_eq (S := T) s h,
        ← IsLocalization.Away.lift_eq (S := T) s h y, e],
      fun e => congrArg _ (hi e)⟩
  · let := Ring.toIntAlgebra T
    exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  · have : IsClosedImmersion (Spec.map (CommRingCat.ofHom r.rangeRestrict)) :=
      .spec_of_surjective _ r.rangeRestrict_surjective
    have := IsOpenImmersion.of_isLocalization (S := T) s
    change IsImmersion (Spec.map (CommRingCat.ofHom r.rangeRestrict ≫ CommRingCat.ofHom _))
    rw [Spec.map_comp]
    infer_instance

/-- A normal model for the residue field, immersed in X
within any given neighborhood. -/
theorem stratum [FiniteTypeZ X] (x : X) (U : X.Opens) (hx : x ∈ U) :
    ∃ (W : Scheme.{0}) (j : W ⟶ X) (η : Spec (X.residueField x) ⟶ W),
      IsImmersion j ∧ Set.range j ⊆ U ∧
      η ≫ j = X.fromSpecResidueField x ∧ Model η := by
  obtain ⟨V, hV, hxV, hi⟩ := exists_isAffineOpen_mem_and_subset hx
  have h : Set.range (X.fromSpecResidueField x) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec, Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.mpr hxV
  obtain ⟨r, hr⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ h)
  have := (FiniteTypeZ.spec_iff _).mp (FiniteTypeZ.of_open hV.fromSpec)
  obtain ⟨T, _, a, g, _, e, hg, _, _⟩ := refine_ring _ _ r.hom
  let := g.toAlgebra
  let η := Spec.map (CommRingCat.ofHom g)
  let j := Spec.map (CommRingCat.ofHom a) ≫ hV.fromSpec
  have comm : η ≫ j = X.fromSpecResidueField x := by
    have : CommRingCat.ofHom a ≫ CommRingCat.ofHom g = r := by ext; exact DFunLike.congr_fun e _
    rw [← Spec.map_comp_assoc, this, hr, IsOpenImmersion.lift_fac]
  have := hg.isDomain g
  have := residue_frac x T j hg comm
  refine ⟨_, j, η, inferInstance, ?_, comm, Model.spec T (X.residueField x)⟩
  rintro _ ⟨z, rfl⟩
  exact hi (hV.range_fromSpec.subset ⟨_, rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
