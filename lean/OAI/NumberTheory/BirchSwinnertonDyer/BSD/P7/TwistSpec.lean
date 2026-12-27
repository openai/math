module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI

/-!
# Comparison for Euler factors with Artin twist
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Abelian BSDSpec.P7
open BSD.Common
open scoped RepNotation

variable {K : Type} [Field K] [NumberField K]

variable [Places K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (A : AV K) (τ : Representation ℂ (Galois K) V)
  (hτ : IsOpen (τ.ker : Set (Galois K)))

def tprod_twist
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {G : Type*} [Group G]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (χ : G →* ℂ) :
    (ρ.twist χ).tprod σ ≃ᵣ (ρ.tprod σ).twist χ := by
  suffices e : (ρ.twist χ).tprod σ = (ρ.tprod σ).twist χ by
    rw [e]
    exact .refl _
  ext g
  simp [TensorProduct.smul_tmul']

include hτ

lemma factor_iff (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (h : ℓ ≠ v.p) (H : H1 A.spec ℓ) (D : Polynomial ℂ) :
    IsFactor v.toPrime (H.ρ.tprod τ) D ↔ D = ofCovariant (A.twistEuler 1 τ) v.toPrime := by
  obtain ⟨e, -⟩ := H.exists_iso A ℓ
  exact isFactor_iff_ofCovariant v ℓ ((A.dual.ρVC ℓ).tprod τ) h _
    (A.twistEuler_one_eq_frobPoly hτ v ℓ h)
    ((e.tensorEquiv (.refl τ)).trans (tprod_twist ..)) D

public theorem isTwist_iff (D : EulerProduct K) :
    IsTwist A.spec τ D ↔ D = ofCovariant (A.twistEuler 1 τ) := by
  constructor
  · intro h
    funext v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    let := padicComplex ℓ
    obtain ⟨H⟩ := H1.nonempty A ℓ
    exact (factor_iff A τ hτ v ℓ hℓ H _).mp
      (h v.toPrime ℓ (mt (dvd_q_iff v ℓ).mp hℓ) H)
  · rintro rfl v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    intro ℓ _ hℓ H
    exact (factor_iff A τ hτ v ℓ (mt (dvd_q_iff v ℓ).mpr hℓ) H _).mpr rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
