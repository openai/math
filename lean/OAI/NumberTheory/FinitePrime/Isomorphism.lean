module

public import OAI.NumberTheory.FinitePrime.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Transport of finite primes

An isomorphism of number fields induces a bijection of their finite primes.
At corresponding primes it gives an isomorphism of residue fields. Thus
the exponent parameter `q = #κ(v)` in the local Euler factor is unchanged.

This generalizes the finite-prime comparison for isomorphic subfields of ℂ
in the abelian BSD formalization.
-/

@[expose] public section

open NumberField NumberField.RingOfIntegers IsDedekindDomain

noncomputable section

namespace OAI.NumberTheory.FinitePrime

variable {K L : Type*} [Field K] [Field L]

/-- The prime of `L` corresponding to `v` is the inverse image under
the isomorphism `𝓞 L ≃+* 𝓞 K` induced by the inverse of `s`. -/
abbrev equivOfRingEquiv (s : K ≃+* L) : FinitePrime K ≃ FinitePrime L :=
  HeightOneSpectrum.equivOfRingEquiv (mapRingEquiv s)

variable (s : K ≃+* L) (v : FinitePrime K)

theorem mem_equivOfRingEquiv_asIdeal (x : 𝓞 L) :
    x ∈ (equivOfRingEquiv s v).asIdeal ↔ (mapRingEquiv s).symm x ∈ v.asIdeal := Iff.rfl

@[simp] theorem equivOfRingEquiv_refl :
    equivOfRingEquiv (RingEquiv.refl K) v = v := by
  ext x
  rw [mem_equivOfRingEquiv_asIdeal]
  rfl

/-- Corresponding primes have canonically isomorphic residue fields. -/
noncomputable def residueFieldEquiv :
    (𝓞 K ⧸ v.asIdeal) ≃+* (𝓞 L ⧸ (equivOfRingEquiv s v).asIdeal) :=
  Ideal.quotientEquiv _ _ (mapRingEquiv s) (Ideal.comap_symm (mapRingEquiv s))

variable [NumberField K] [NumberField L]

@[simp] theorem absNorm_equivOfRingEquiv :
    (equivOfRingEquiv s v).asIdeal.absNorm = v.asIdeal.absNorm :=
  Nat.card_congr (residueFieldEquiv s v).symm.toEquiv

end OAI.NumberTheory.FinitePrime
