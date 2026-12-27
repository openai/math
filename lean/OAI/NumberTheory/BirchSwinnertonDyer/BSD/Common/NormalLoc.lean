module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Algebra.Field.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Dense normal locus of integral arithmetic affine
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]

private lemma normal_loc_aux (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Algebra R A]
    (h : Algebra.FormallySmooth R (FractionRing A)) :
    ∃ s : A, s ≠ 0 ∧ IsIntegrallyClosed (Localization.Away s) := by
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType ℤ R A)
  have : Algebra.IsSmoothAt R (⊥ : Ideal A) := by
    have : IsLocalization (⊥ : Ideal A).primeCompl (FractionRing A) := by
      rw [Ideal.primeCompl_bot]; infer_instance
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl (FractionRing A) _).restrictScalars R)
  obtain ⟨s, hs, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := (⊥ : Ideal A))
  have hs : s ≠ 0 := fun he => hs (he ▸ Ideal.zero_mem _)
  have := IsLocalization.Away.isDomain (Localization.Away s) hs
  exact ⟨s, hs, (SmoothIntegral.etale_normal (MvPolynomial (Fin n) R) _).2⟩

/-- By inverting one nonzero element, can make a finite type domain normal. -/
theorem normal_loc : ∃ s : A, s ≠ 0 ∧ IsIntegrallyClosed (Localization.Away s) := by
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp ℤ A (FractionRing A)
  obtain _ | ⟨p, _, _⟩ := CharP.exists' A
  · have := charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
    have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := FractionRing A)
      (Subsingleton.elim _ _)
    have := Algebra.EssFiniteType.of_comp ℤ ℚ (FractionRing A)
    have : Algebra.FormallySmooth ℤ ℚ :=
      Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
    exact normal_loc_aux A ℤ (Algebra.FormallySmooth.comp _ ℚ _)
  · let := (ZMod.castHom (dvd_refl p) A).toAlgebra
    have := Algebra.EssFiniteType.of_comp ℤ (ZMod p) (FractionRing A)
    exact normal_loc_aux A (ZMod p) inferInstance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
