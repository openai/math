module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Duality
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Final
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash.Scalar
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.LowerClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.KioskClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Counter

private theorem scalarAPI : ScalarAPI :=
  Cash.scalar kioskAPI

/-- Coupon duality (P9 price:thm:duality). -/
theorem Counter.couponDuality : CouponDuality :=
  coupon_duality lowerAPI scalarAPI

theorem dualityAPI : DualityAPI :=
  duality_api couponDuality scalarAPI

end OAI.NumberTheory.Langlands.BlochKato.Price
