module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts

/-!
# Preservation of L-M structure in samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open Arith Filter

class FlueAPI : Prop where
  valid [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    [∀ i, Full (R i)] [Full S] {p : Passage U R S} {v w} {br : PlaceBridge p v w}
    {e : w.Eval} (s : br.Sample e) :
    s.flue.Valid 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
