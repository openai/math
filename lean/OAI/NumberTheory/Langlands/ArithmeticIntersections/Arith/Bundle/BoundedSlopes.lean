module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Bounded slopes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith}

/-- Slope bounds on cuts and quotients.

* Lower bound `a` on slopes of quotients, taking quotient degree as bundle
  degree minus cut degree.
* Upper bound `b` on slopes of cuts.

No condition `a ≤ b` is included. -/
structure SlopesIn (A : R.Bundle) (a b : ℝ) : Prop where
  lower (X : A.Cut) : A.d X ≤ ((A.deg - a * (A.rank - R.rank X.obj) : ℝ) : EReal)
  upper (X : A.Cut) : A.d X ≤ ((b * R.rank X.obj : ℝ) : EReal)

/-- The bundle has some upper and lower slope bounds. -/
def BoundedSlopes (A : R.Bundle) : Prop := ∃ a b, A.SlopesIn a b

lemma SlopesIn.boundedSlopes {A : R.Bundle} {a b} (h : A.SlopesIn a b) :
    A.BoundedSlopes :=
  ⟨_, _, h⟩

lemma Neutral.slopesIn {A : R.Bundle} (h : A.Neutral) : A.SlopesIn 0 0 where
  lower X := by simpa [h.deg] using h.nonpos X
  upper X := by simpa using h.nonpos X

lemma Neutral.boundedSlopes {A : R.Bundle} (h : A.Neutral) : A.BoundedSlopes :=
  h.slopesIn.boundedSlopes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
