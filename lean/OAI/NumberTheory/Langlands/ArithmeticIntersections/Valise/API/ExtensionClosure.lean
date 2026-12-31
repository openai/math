module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure

/-!
# Closing Valise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith

theorem API.proved : API := by
  exact @api LimitsAPI.proved DiagonalAPI.proved LimitSpecAPI.proved GoodModelAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
