module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationSecondPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FirstTests

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem second_prices : SecondPrices := by
  have := pricingTheory
  have := apertureTheory
  have := artinComparison
  have := Arith.HaveTiltTrick.proved
  have := Arith.HaveCanSpec.proved
  have := Arith.haveGroupingKit
  have := Win.roomAPI
  have := firstTests
  exact second_prices_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
