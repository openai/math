module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Aurora
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.EarlyEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem earlyTheory : EarlyTheory := by
  have := earlyEnergyTheory
  have := modesTheory.{0}
  exact sunrise

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
