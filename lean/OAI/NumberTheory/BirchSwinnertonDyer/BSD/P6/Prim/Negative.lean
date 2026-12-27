module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ref
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Negative unit from dyadic inertia
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

def evenPrime : Primes := ⟨2,Nat.prime_two⟩

theorem odd_gauss : ∃ τ ∈ (ratPlace evenPrime).inertia, τ ∉ gSub := by
  have h := inertia_cycMod_prime_pow (ratPlace evenPrime) 2
  have he : -1 ∈ (ratPlace evenPrime).inertia.map (cycMod ℚ 4) := by
    change (ratPlace evenPrime).inertia.map (cycMod ℚ 4) = ⊤ at h
    rw [h]; trivial
  obtain ⟨τ, hτ, hχ⟩ := he
  refine ⟨τ, hτ, fun hh => ?_⟩
  have := val_gaussChar τ
  rw [(gaussChar_eq_one τ).mpr hh, hχ] at this
  revert this
  decide

theorem negative_cycle_all :
    ∃ τ ∈ (ratPlace evenPrime).inertia, τ^2 ∈ gSub ∧
      ∀ p : Primes, p.val ≠ 2 → beta p (τ^2) = -1 := by
  obtain ⟨τ, hτ, hg⟩ := odd_gauss
  refine ⟨τ, hτ, (gChar_eq_one _).mp ?_, fun p hp => Units.ext ?_⟩
  · rw [map_pow]; rcases Int.units_eq_one_or (gChar τ) with h|h <;> simp [h]
  · have ne : (ratPlace evenPrime).p ≠ p := by
      have : evenPrime ≠ p := by rintro rfl; exact hp rfl
      simpa
    rw [beta_sq p hg, cyc_inertia _ ne hτ]
    simp

theorem negative_cycle (p : Primes) (hp : p.val ≠ 2) :
    ∃ τ ∈ (ratPlace evenPrime).inertia, τ^2 ∈ gSub ∧ beta p (τ^2) = -1 := by
  obtain ⟨τ, hτ, hg, h⟩ := negative_cycle_all
  exact ⟨τ,hτ,hg,h p hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
