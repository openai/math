module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorClosure

/-!
# Closure of color theory with price/aperture
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed


theorem ColorTheory.proved : ColorTheory := by
  have := Price.pricingTheory
  have := Price.archPriceTheory
  have := Price.apertureTheory
  exact inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
