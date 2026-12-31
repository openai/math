module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-! # Testing strength with ordinary slopes (`amb:ordinary-strong`) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class StrongTestAPI : Prop where
  strong {R S : Arith} [Full R] [Full S] (m : Map R S) (v : ℕ → R.Place) :
    Pairwise (fun i j => (v i).Coprime (v j)) →
      (∀ A x, (m.bundle A).tiltSup [] x = A.tiltSup [] x) →
        m.Strong

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
