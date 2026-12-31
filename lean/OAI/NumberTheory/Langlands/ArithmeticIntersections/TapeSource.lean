module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Tape sources

Widths in the data are all real; the source is used at nonnegative widths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- The bundles underlying the sources of a tape. -/
structure TapeSource (R : Arith) where
  mult : ℝ
  T : ℝ → R.Bundle

variable {R : Arith}

/-- Neutrality and ranks of the source bundles. -/
structure TapeSource.Valid (t : TapeSource R) : Prop where
  mult_pos : 0 < t.mult
  neutral : ∀ {w : ℝ}, 0 ≤ w → (t.T w).Neutral
  rank : ∀ {w : ℝ}, 0 ≤ w → (t.T w).rank = t.mult * w

end OAI.NumberTheory.Langlands.ArithmeticIntersections
