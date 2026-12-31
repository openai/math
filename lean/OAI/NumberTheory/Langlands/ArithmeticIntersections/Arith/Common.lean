module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-! Any sequence of positive neutral spectators has a common multiple. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

def CommonSpectators (R : Arith) : Prop :=
  ∀ y : ℕ → R.B, (∀ n, Bundle.Neutral (y n)) → (∀ n, 0 < R.rank (R.gen (y n))) →
    ∃ Y : R.B, Bundle.Neutral Y ∧ 0 < R.rank (R.gen Y) ∧
      ∀ n, ∃ Z : R.B, Bundle.Neutral Z ∧ Nonempty (IsoA (y n ⊗ₒ Z) Y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
