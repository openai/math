module

public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureOfferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PriceClosureEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase

/-! # Early spectrum -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem spectrum (F : GField) : IsSpectrum (ramPrimes F) (frobLaw F) := by
  let := offerAPI
  let := earlyTheory
  exact early_spectrum F

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
