module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Reduction
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Law
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Split

theorem of_realizations [HasWireRealizations.{0}] : Law ∧ Statement := by
  have := Battery.law_of
  exact assembly

theorem law : Law := by
  exact (@of_realizations HasWireRealizations.proved).1

/-- P1 `exist:split`. -/
theorem existence : Statement := by
  exact (@of_realizations HasWireRealizations.proved).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Split
