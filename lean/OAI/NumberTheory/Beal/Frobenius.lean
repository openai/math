module
import Mathlib.RingTheory.Invariant.Galois

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.RingTheory.Frobenius

public section
noncomputable section
set_option autoImplicit false

open NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Beal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1

theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K,
    v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by
  -- Similarly to the relative version in Transcendence/Arith/Place/Unramified.lean.
  have : Finite (𝓞 K ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    change Ideal.absNorm _ ≠ 0
    rw [v.absNorm_eq]
    exact pow_ne_zero _ v.resPrime.property.ne_zero
  let invariant := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g b).trans
        (congrArg (fun z : 𝓞 K => (z : K)) (hb g))⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  refine ⟨σ, fun x => ?_⟩
  exact (v.abv_lt_one_iff (σ • x - x ^ v.resPrime.val)).mpr (hσ x)

end OAI.NumberTheory.Beal
