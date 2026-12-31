module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval

/-!
# Recovering evaluations along a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class SampleAPI : Prop where
  sample {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    (br : PlaceBridge p v w) (e : w.Eval) : Nonempty (br.Sample e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
