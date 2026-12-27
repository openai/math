module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five


abbrev A := Star.E 5

/-- In terms of intrinsic period (includes both real components)
and regulator in the twice-origin convention. -/
def ratio : ℝ :=
  2 * ‖deriv A.entireL 1‖ / (A.period * A.regulator)

structure Hints : Prop where
  /-- In place of the input from the Tian–Yuan–Zhang parity theorem. -/
  oddSquare : ∃ k : ℕ, Odd k ∧ ratio = (k:ℝ)^2
  /-- In place of the input from Kobayashi:
    at a simple zero, finiteness, and agreement away from 2 and 5
    of valuations of Sha order and the ratio, when an integer. -/
  good : A.analyticRank = 1 → Finite A.Sha ∧
    ∀ n : ℕ, ratio = (n:ℝ) → ∀ p : Nat.Primes,
      p.val ≠ 2 → p.val ≠ 5 →
        (Nat.card A.Sha).factorization p.val = n.factorization p.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five
