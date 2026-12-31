module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FrobSpectrumTheory.FrobTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FrobFromG
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureEarly

/-!
# Frobenius spectra: assembly
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem frobSpectrumTheory : FrobSpectrumTheory := by
  exact frobSpectrumTheory_of_gField First.spectrum

end OAI.NumberTheory.Langlands.ArithmeticIntersections
