module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed

/-!
# Tate's cohomological pole formula

For a normal integral scheme of finite type over ℤ, a pure, integral
system of local factors realized via a generic representation as in
`Realizes` (includes the lisse-on-a-dense-open case; only weak continuity
of trace required).
No hypothesis of separation.
We use cohomological representations and **geometric** Frobenius.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory Abelian Trace

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- Tate multiplicity after twisting by j. -/
def tateDim (V : Rho (Galois k)) (ℓ : Nat.Primes)
    [Algebra ℚ_[ℓ] ℂ] (j : ℕ) : ℕ :=
  (V.twist (cyclo k ℓ ^ j)).ss.invDim

/-- Everywhere pure and integral with fixed coefficient field, and bounded rank. -/
def Good (Λ : Factors X) (w : ℕ) : Prop :=
  Tame Λ ((w : ℝ) / 2) ∧
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ x : CP X, PureAt E x.q w (Λ x)

/-- Pole theorem conclusion for one realization; in particular continuation
and pole order at `dim X + j` if `w = 2*j`. -/
def Verdict (Λ : Factors X) (w : ℕ) (V : Rho (Galois k))
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Prop :=
  ∃ m, HasOrders Λ w m ∧
    (CharZero k → ∀ s, m s ≠ 0 → s = edge X w ∧ Even w) ∧
    (∀ j : ℕ, w = 2*j → m (edge X w) = tateDim V ℓ j)

/-- Pole theorem and independence. -/
def TateGoal : Prop :=
  Independence ∧
    ∀ (k : Type) [Field k] (X : Scheme.{0}) (η : Spec (.of k) ⟶ X)
      (Λ : Factors X) (w : ℕ)
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois k)),
      Model η →
      ringChar k ≠ ℓ →
      Realizes η ℓ V Λ →
      Good Λ w →
      Verdict Λ w V ℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
