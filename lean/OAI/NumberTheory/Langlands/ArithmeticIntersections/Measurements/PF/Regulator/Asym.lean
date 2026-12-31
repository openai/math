module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator

/-!
# The secant certificate

`Asym A F x y c`: for small positive `δ`, on primes in `F` there is a
blend certificate (in every sample) for `x δ` as an interpolation
between `x 0` and what can be drawn from `y`. Interpolation weight
`δ * A.rate`; cost slack `δ * (c + ε)`.

The key sensor lemma proves such a certificate. For self-comparison
we use `F = Set.univ`; for the charged sensor comparison we can leave
out the measured primes.

Also here: the predicates used to make a market.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator

open Filter
open scoped Topology

variable {N L : Type} [Finite L] {B : Samples N} (R : Regulator B)

def Asym (A : Account) (F : Set Nat.Primes) (x : ℝ → B.Pack L) (y : B.Pack L) (c : ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ (h : δ * A.rate ∈ Set.Icc 0 1) (p : Nat.Primes), p ∈ F → ∀ i,
      (B.loc p i).D.Blend (.pair _ h)
        ((x δ p i).shift (-(δ * (c + ε)) : ℝ))
        (fun b => if b then R.draw A y p i else x 0 p i)

structure Regular (x : B.Pack L) : Prop where
  safe : R.Safe x
  asym : ∃ c, ∀ A : Account, A.t = 1 → R.Asym A Set.univ (fun _ => x) x c

structure Dil (x : ℝ → B.Pack L) : Prop where
  safe : ∀ {a}, 0 ≤ a → R.Safe (x a)
  asym : ∀ {a}, 0 ≤ a → ∃ c, ∀ A : Account,
    R.Asym A Set.univ (fun _ => x a) (x (A.t * a)) c
  blend {ι : Type} [Finite ι] (w : Weight ι) (s v : ι → ℝ) : (∀ i, 0 ≤ s i) →
    B.Blend w (B.vert (w.bary v) (x (w.bary s))) (fun i => B.vert (v i) (x (s i)))

structure Compare (E : Finset Nat.Primes) (x : ℝ → B.Pack L) (y : B.Pack L) (c : ℝ) : Prop where
  regular : E.Nonempty → ∀ᶠ δ in 𝓝[≥] (0 : ℝ), R.Regular (x δ)
  asym : ∀ h : E.Nonempty, R.Asym (.standard h) (E : Set Nat.Primes)ᶜ x y c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
