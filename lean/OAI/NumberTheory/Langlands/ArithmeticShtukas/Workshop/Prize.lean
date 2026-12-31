module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cusp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop

/-!
# The determinant charge theorem goal

Statement parametrized by a *construction*. Construction used
for the target theorem defined separately.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop

universe u

variable (w : Workshop.{u}) [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers]

/-- Input from the experiments. -/
def Initiated : Prop :=
  ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], (w.construction T).Ready

/-- Theorem 1.4.2, for a specific construction. -/
def Prize : Prop :=
  ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], (w.construction T).WorksForCusps

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop
