module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Proof

/-!
Mosaic assembly.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

theorem mosaic [Oscillator.Process] [Literal.Helpers] [Vertical.GateAPI] : Mosaic.API := by
  exact Mosaic.proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
