module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Readout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ReadoutProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice

/-!
# Readout closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem readoutAPI : ReadoutAPI := by
  let := Price.apertureTheory
  let := Price.pricingTheory
  let := Price.archPriceTheory
  exact Mixed.readoutAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
