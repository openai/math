module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawArithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs
public import Mathlib.NumberTheory.Padics.Complex


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Abelian Conductor CategoryTheory Filter

variable (E : Points ℚ) (ℓ : Nat.Primes)

/-- Conclusions at a prime, writing v for the rational product V. -/
structure ValuationLaw {q : Nat.Primes} (χ : Character q ℓ.val) (v : ℚ) : Prop where
  ok : χ.Sound E
  rational : χ.V E = v

  -- ν = v_ℓ(V), including infinity at zero.
  zero : v = 0 ↔ E.rank < (E.over (K q ℓ.val)).rank
  sha : v ≠ 0 → padicValRat ℓ.val v =
    (E.rank : ℤ) + padicValNat ℓ.val (E.over (K q ℓ.val)).shaOrder

  -- Central value test and gap of two.
  minimum : v ≠ 0 ∧ padicValRat ℓ.val v = E.rank ↔ Minimal E ℓ q
  gap : ¬ Minimal E ℓ q → v ≠ 0 → (E.rank : ℤ) + 2 ≤ padicValRat ℓ.val v

  -- In dimension one all individual θ have the same valuation
  -- normalized at π = 1 - ζ, namely ν. Also record conjugacy.
  theta : E.dim = 1 →
    (∃ f : Polynomial ℚ, ∀ ζ : ℂ, IsPrimitiveRoot ζ ℓ.val →
      χ.theta E ζ = Polynomial.aeval ζ f) ∧
    Nonempty (ℂ →+* PadicAlgCl ℓ.val) ∧
    ∀ ζ : ℂ, IsPrimitiveRoot ζ ℓ.val → ∀ i : ℂ →+* PadicAlgCl ℓ.val,
      ‖i (χ.theta E ζ)‖ ^ (ℓ.val - 1) = ‖(v : ℚ_[ℓ])‖

structure Conclusions (P : BiLine E E) : Prop extends Arithmetic E ℓ P where
  values : ∀ q ∈ eligible E ℓ, ∀ χ : Character q ℓ.val, ∃ v, ValuationLaw E ℓ χ v

  -- Upper relative density bound for vanishing, by giving a set
  -- of exact relative density which contains all the exceptions.
  failure : HasConditionalDensity (eligible E ℓ) {q | ¬ Minimal E ℓ q}
    (1 - proportion ℓ.val E.dim E.rank)
  nonvanishing : ∀ q ∈ eligible E ℓ, Minimal E ℓ q →
    ∀ (χ : Character q ℓ.val) (ζ : ℂ), IsPrimitiveRoot ζ ℓ.val → χ.L E ζ ≠ 0

/-- Divisibility of central values; applicability to non-CM elliptic
curves for every sufficiently large ℓ. -/
structure CentralValues : Prop where
  law (E : Points ℚ) (ℓ : Nat.Primes) (P : BiLine E E) :
    Hypotheses E ℓ P → Conclusions E ℓ P
  elliptic (E : Points ℚ) : E.IsAV → E.dim = 1 →
    (∃ P, AutoDual E P ∧ P.IsPolarization (-𝟙 E)) ∧
    (NonCM E → ∀ᶠ ℓ in cofinite, ∀ P, AutoDual E P → Hypotheses E ℓ P)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
