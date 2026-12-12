module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import Mathlib.Algebra.Order.Ring.StandardPart


@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

variable [M : World] [Arith M]

/-- Limited (bounded by a standard constant in absolute value). -/
def Limited (x : ★ ℝ) : Prop :=
  ∃ n : ℕ, |x| ≤ n

/-- Infinitesimal. -/
def Tiny (x : ★ ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → |x| < q

/-- Positive infinite. -/
def Huge (x : ★ ℝ) : Prop :=
  ∀ n : ℕ, (n : ★ ℝ) < x

/-- Standard part (junk value if not limited). -/
def st (x : ★ ℝ) : ℝ :=
  ArchimedeanClass.stdPart x

/-- x ≤ u^{a+o(1)}, where u is positive infinite. One-sided. -/
def Cost (u : ★ ℝ) (a : ℝ) (x : ★ ℝ) : Prop :=
  ∀ q : ℚ, a < q → x ≤ u ^ (q : ★ ℝ)

/-- x ≤ u^{o(1)}. One-sided. -/
def Subpower (u x : ★ ℝ) : Prop :=
  Cost u 0 x

/-- x ≤ u^{O(1)}. One-sided. -/
def Poly (u x : ★ ℝ) : Prop :=
  ∃ n : ℕ, x ≤ u ^ n

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
