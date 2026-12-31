module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAggregate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ContactTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.RamPrimes

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem aggregateTheory : AggregateTheory := by
  have := artinComparison
  have := PNT.pDiffLaws
  have := localContactSum
  exact ⟨fun K _ _ _ => aggregate_from (finite_ramPrimes K)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
