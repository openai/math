module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# DVR implies smooth for curves over algebraically closed fields
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

namespace Sch
open IsLocalRing Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]


private lemma exists_global_uniformizer [IsDomain A] (m : Ideal A) [m.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime m)] :
    ∃ t : A, Irreducible (algebraMap A (Localization.AtPrime m) t) := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime m)
  obtain ⟨⟨t,d⟩,e⟩ := IsLocalization.surj m.primeCompl u
  exact ⟨t, e ▸ (irreducible_mul_isUnit (IsLocalization.map_units _ d)).mpr hu⟩

private lemma transcendental_of_nonunit [IsDomain A] {t : A} (ht : t ≠ 0)
    (hn : ¬ IsUnit t) : Transcendental K t := by
  intro h
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
    (⟨t,h.isIntegral⟩ : integralClosure K A)
  have : algebraMap K A z = t := congrArg Subtype.val hz
  subst t
  exact hn ((isUnit_iff_ne_zero.mpr (ne_zero_of_map ht)).map _)

private lemma unramified_of_uniformizer (R : Type) [CommRing R] [Algebra K R]
    [Algebra R A] [IsScalarTower K R A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (t : R)
    (ht : maximalIdeal (Localization.AtPrime m) =
      Ideal.span {algebraMap R (Localization.AtPrime m) t}) :
    Algebra.IsUnramifiedAt R m := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType K R A
  have : Algebra.FiniteType K m.ResidueField := .trans (S := A) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing K m.ResidueField

  let := Localization.AtPrime.algebraOfLiesOver (m.under R) m
  rw [Algebra.isUnramifiedAt_iff_map_eq (p := m.under R)]
  refine ⟨Algebra.isSeparable_tower_top_of_isSeparable K _ _, ?_⟩
  have iff (x : R) : algebraMap R (Localization.AtPrime m) x ∈ maximalIdeal _ ↔ x ∈ m.under R := by
    rw [IsScalarTower.algebraMap_apply R A _,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ m]
    rfl
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x h => (iff x).mpr h) ?_
  rw [ht, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem _ ((iff t).mp (ht ▸ Ideal.mem_span_singleton_self _))


private lemma standard_poly (B : Type) [CommRing B] :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap B B[X]) := by
  let e := MvPolynomial.uniqueAlgEquiv B Unit
  have h : RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap B (MvPolynomial Unit B)) := by
    simpa using AffineSpace.standard_C (R := B) (ι := Unit)
  rw [← e.toAlgHom.comp_algebraMap]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e.toRingEquiv h

lemma smooth_of_dvr_aux (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime m)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K A) := by
  rw [RingHom.locally_iff_span_eq_top]
  by_contra hc
  obtain ⟨m,hm,hm'⟩ := Ideal.exists_le_maximal _ hc
  have := h m
  obtain ⟨t,ht⟩ := exists_global_uniformizer m
  let : Algebra K[X] A := (aeval t).toAlgebra
  have : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq' (aeval t).comp_algebraMap.symm
  have : Algebra.FinitePresentation K[X] A := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K K[X] A)
  have : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (transcendental_iff_injective.mp (transcendental_of_nonunit (t := t) (ne_zero_of_map ht.ne_zero)
      fun u => ht.not_isUnit (u.map _)))

  have : Algebra.IsUnramifiedAt K[X] m := by
    apply unramified_of_uniformizer (K := K) _ m X
    rw [IsScalarTower.algebraMap_apply _ A _, show algebraMap K[X] A X = t from aeval_X _]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := K[X]) m
  obtain ⟨f,hf,he⟩ := Algebra.exists_etale_of_isEtaleAt (R := K[X]) m
  rw [Ideal.span_le] at hm'
  apply hf
  apply hm'
  rw [_root_.Set.mem_ofPred, IsScalarTower.algebraMap_eq K K[X] A, ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq]
  exact (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
    (RingHom.etale_algebraMap.mpr he)).comp (standard_poly K)


lemma smooth_of_dvr (X : Sch K)
    [LocallyOfFiniteType X.scheme.hom] [AlgebraicGeometry.IsIntegral X.scheme.left]
    (h : ∀ p : X.scheme.left, IsClosed {p} →
      IsDiscreteValuationRing (X.scheme.left.presheaf.stalk p)) :
    SmoothOfRelativeDimension 1 X.scheme.hom := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  apply ringProp_of_charts (@SmoothOfRelativeDimension 1)
  intro F _ g x
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  refine ⟨c,hc,?_⟩
  have : Nontrivial c.S := (c.lift hc).domain_nontrivial
  have : IsDomain c.S := (affine_isIntegral_iff (.of c.S)).mp
    (isIntegral_of_isOpenImmersion (X.probe c.pt))
  let : Algebra K c.S := c.a.toAlgebra
  have : Algebra.FiniteType K c.S := c.finiteType
  refine smooth_of_dvr_aux K c.S fun m hm => ?_
  let f := X.probe c.pt
  let p : Spec (.of c.S) := ⟨m,inferInstance⟩
  have hp : p ∈ f ⁻¹' closedPoints _ := by
    rw [f.isOpenEmbedding.preimage_closedPoints]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr hm
  have := h (f p) hp
  let e : (X.scheme.left.presheaf.stalk (f p)) ≃+* Localization.AtPrime m :=
    (asIso (f.stalkMap p) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
