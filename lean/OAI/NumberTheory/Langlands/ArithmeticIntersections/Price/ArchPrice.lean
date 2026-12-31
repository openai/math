module

public import OAI.NumberTheory.Langlands.PriceArchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAggregate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem archPriceTheory : ArchPriceTheory := by
  have := artinComparison
  have := aggregateTheory
  exact ⟨fun _ _ _ _ hs => arch_price hs (AggregateTheory.aggregate _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
