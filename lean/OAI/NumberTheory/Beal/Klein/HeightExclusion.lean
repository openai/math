import Mathlib.Data.Int.GCD

namespace OAI.NumberTheory.Beal.Klein

/-- Exclusion of primitive signed solutions of signature (3, 4, 7) below the height bound. -/
def HeightExclusion : Prop :=
  ∀ u v z : ℤ, u ^ 4 + v ^ 3 = z ^ 7 → u ≠ 0 → v ≠ 0 → z ≠ 0 →
  Int.gcd u v = 1 → (u ^ 4).natAbs ≤ 2 ^ 240 →
  (v ^ 3).natAbs ≤ 2 ^ 240 → (z ^ 7).natAbs ≤ 2 ^ 240 → False

end OAI.NumberTheory.Beal.Klein
