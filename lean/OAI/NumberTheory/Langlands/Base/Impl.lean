module

public import OAI.NumberTheory.Langlands.Base.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
import OAI.NumberTheory.Langlands.OCRealization

/-!
# Validity conditions

This file is an implementation module; use `Valid` and the associated projection
modules, not these definitions directly.
-/

namespace OAI.NumberTheory.Langlands.Base

/-- Extra conditions: existentially closed at some cardinal, separating above
given thresholds, and admits ordinary coordinates. -/
public def Conditions (B : Base) (D : ℝ → ℕ) : Prop :=
  (∃ Λ, B.R.EC Λ) ∧ B.R.SeparatesAbove D ∧ B.Ordinary

end OAI.NumberTheory.Langlands.Base
