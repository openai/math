module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayProof

/-!
# Horizontal unary anchoring closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped MotionKit

theorem RayLaw.proved : RayLaw := by
  have := motionKit
  exact rayLawProof

end OAI.NumberTheory.Langlands.ArithmeticShtukas
