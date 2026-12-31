module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WidthProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FirstTests
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ArchPrice

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem widthTheory : WidthTheory := by
  have := scoutTheory
  have := Price.firstTests
  have := Win.roomAPI
  have := Arith.HaveCanSpec.proved
  have := Arith.HaveTiltTrick.proved
  have := Arith.haveGroupingKit
  have := Price.pricingTheory
  have := Price.archPriceTheory
  exact width_theory_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
