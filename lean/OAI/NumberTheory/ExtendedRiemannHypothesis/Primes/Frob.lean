module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet
public import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

/-- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff

/-- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

/-- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

/-- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

/-- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
