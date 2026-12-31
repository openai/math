module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.FinalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Combine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Band
import OAI.NumberTheory.Langlands.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.AquaClosure

/-! # Arithmetic directed prices -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Arith Pricing

/-- Arithmetic directed prices (palette, small tags). -/
theorem pricesAPI : PricesAPI := by
  constructor
  intro R _ _ W _ h N _ _
  have := bandAPI R
  have := Tensor.widthAPI
  have := kernelAPI
  exact prices_of_components Junction.duelTheorem extractionAPI h N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
