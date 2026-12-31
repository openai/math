module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import Mathlib.Data.EReal.Operations

/-! Height (negative of degree, for neutral bundles). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped ENNReal

variable {R : Arith}

/-- Height, negative degree in the neutral case. -/
def height (A : R.Bundle) (x : A.Cut) : ℝ≥0∞ := (-A.d x).toENNReal

variable {A : R.Bundle}

theorem Neutral.coe_height (h : A.Neutral) (x : A.Cut) :
    (A.height x : EReal) = -A.d x := by
  exact EReal.coe_toENNReal (EReal.neg_nonneg.mpr (h.nonpos _))

theorem Neutral.neg_height (h : A.Neutral) (x : A.Cut) :
    -(A.height x : EReal) = A.d x := by
  rw [h.coe_height, neg_neg]

theorem height_ne_top_iff (A : R.Bundle) (x : A.Cut) :
    A.height x ≠ ⊤ ↔ A.d x ≠ ⊥ := by
  simp [height]

theorem Neutral.height_eq_zero_iff (h : A.Neutral) {x : A.Cut} :
    A.height x = 0 ↔ A.Clear x := by
  simp [Clear, ← h.neg_height]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
