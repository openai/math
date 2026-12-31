module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI

/-!
# Evaluation bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

theorem evalAssumption [EvalMPAPI] : EvalAssumption := by
  intro R S _ _ m _ v w h
  exact ⟨m.eval_mp h, fun e X _ => by rw [one_mul,m.eval_len h]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
