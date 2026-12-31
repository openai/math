module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong

/-!
# Arithmetic minimization

Kit of minimization laws in an ambient dense setup.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class HaveMinimize : Prop where
  strong [HaveSun] {R : Arith} [Full R] (ha : Ambient R) {V : Type} (p : V → R.Place)
    (hc : Pairwise fun i j => (p i).Coprime (p j)) : (R.setup p).StrongTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
