module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole

/-!
# Portable: correction engine

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


/-- Internal correction theorem. -/
class Engine : Prop where
  correct {R : Arith} [Full R] [Trimmed R] [DiagRet R] [FormComplete R]
    {A : R.Bundle} {V : Set R.Place} :
    Sizes R → Room V → Accessible A → Correctable A A.slope V

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
