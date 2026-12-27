module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-!
# The coefficient ring

ℤ[ζ₅] is principal. And an action of it can be specified by a
single endomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Polynomial NumberField IsCyclotomicExtension

lemma coefficient_ring {A : Type*} [Ring A] (t : A)
    (ht : ∑ i ∈ Finset.range 5, t ^ i = 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsPrincipalIdealRing R)
      (act : R →+* A) (ζ : R), act ζ = t := by
  suffices ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsCyclotomicExtension {5} ℚ K by
    obtain ⟨K,_,_,_⟩ := this
    have hζ := zeta_spec 5 ℚ K
    let b := hζ.integralPowerBasis
    have p : minpoly ℤ b.gen = cyclotomic 5 ℤ := by
      rw [← minpoly.algebraMap_eq (B' := K) Subtype.val_injective,
        cyclotomic_eq_minpoly hζ (by decide), IsPrimitiveRoot.integralPowerBasis_gen]
      rfl
    have e : aeval t (minpoly ℤ b.gen) = 0 := by
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      simpa [p, cyclotomic_prime] using ht
    exact ⟨𝓞 K, inferInstance, Rat.five_pid K, (b.lift t e).toRingHom, _, b.lift_gen t e⟩
  refine ⟨CyclotomicField 5 ℚ, inferInstance, inferInstance, ?_⟩
  convert! CyclotomicField.isCyclotomicExtension 5 ℚ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
