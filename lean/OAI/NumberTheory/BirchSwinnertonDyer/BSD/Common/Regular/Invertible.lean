module

public import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Exactness

/-! # Invertibility is local -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
open TensorProduct

private lemma locContract (s : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization s S] [Module.Invertible S (S ⊗[R] M)] :
    Function.Bijective (IsLocalizedModule.map s (mk R S _ 1) (Algebra.linearMap R S)
      (contractLeft R M)) := by
  let f : Module.Dual R M →ₗ[R] Module.Dual S (S ⊗[R] M) :=
    IsLocalizedModule.mapExtendScalars s (mk R S M 1) (Algebra.linearMap R S) S
  have hf : IsBaseChange S f :=
    (isLocalizedModule_iff_isBaseChange s S f).mp
      (Module.FinitePresentation.isLocalizedModule_mapExtendScalars ..)
  let e := (AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M).trans
    (TensorProduct.congr hf.equiv (.refl ..))
  suffices IsLocalizedModule.map s (mk R S _ 1) (Algebra.linearMap R S)
      (contractLeft R M) = ((contractLeft S _) ∘ₗ e.toLinearMap).restrictScalars R by
    rw [this]
    exact Module.Invertible.bijective.comp e.bijective
  apply IsLocalizedModule.linearMap_ext s (mk R S _ 1) (Algebra.linearMap R S)
  apply TensorProduct.ext
  ext φ x
  simp only [LinearMap.compr₂ₛₗ_apply]
  rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]
  simp [e, AlgebraTensorModule.distribBaseChange_tmul, hf.equiv_tmul]
  exact (IsLocalizedModule.map_apply s (mk R S M 1) (Algebra.linearMap R S) φ x).symm

theorem invertible_of_maximal
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      Module.Invertible (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M)) :
    Module.Invertible R M := by
  constructor
  exact bijective_of_isLocalized_maximal _
    (fun p _ => mk R (Localization.AtPrime p) _ 1)
    _ (fun p _ => Algebra.linearMap R (Localization.AtPrime p))
    _ (fun p _ => locContract ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular
