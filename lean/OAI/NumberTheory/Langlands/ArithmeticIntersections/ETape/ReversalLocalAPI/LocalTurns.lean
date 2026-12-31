module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalLocalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.ReverseLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval

/-!
## Local turns
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith


public lemma ReversalLocalAPI.proved [EvalSimplex] : ReversalLocalAPI := by
  constructor
  intro R S _ _ P L Q t r F c p h h' hc ht hq hr hl he
  let k := hr p
  apply hc.local_of_match ht hq k hl
  intro f
  have m := (k.matches_iff.mpr (k.eval_symm_eval f))
  exact ⟨_,m,he _ _ m⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
