module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.ResizeLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ResizeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.HorizontalClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure

/-!
# Activating width laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

open scoped MotionKit

theorem Vice.ResizeLaw.proved : Vice.ResizeLaw := by
  have := motionKit
  have := Emission.PairYears.horizontalLaw
  exact resizeLawProof

end OAI.NumberTheory.Langlands.ArithmeticShtukas
