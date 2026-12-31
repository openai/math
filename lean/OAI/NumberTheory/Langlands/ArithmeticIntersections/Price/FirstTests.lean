module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SectorTests
import OAI.ArithmeticGeometry.Langlands.BranchClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

theorem firstTests : FirstTests := by
  have := boxBranchAPI
  exact first_tests

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
