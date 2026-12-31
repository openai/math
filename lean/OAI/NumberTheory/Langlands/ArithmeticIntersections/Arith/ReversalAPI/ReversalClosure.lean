module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild.ReversalExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure

/-!
# Closure: reversal existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem ReversalAPI.proved : ReversalAPI := by
  have := envelopeAPI
  exact ReversalBuild.reversalAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
