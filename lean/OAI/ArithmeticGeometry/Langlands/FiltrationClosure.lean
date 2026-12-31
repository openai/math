module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightsTheory
import OAI.NumberTheory.Langlands.BlochKato.Filtration
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.SplittingClosure

/-! Final closure, via `WeightSplitting`. -/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands BlochKato

open scoped Period.Canonical

public theorem weightFiltrationTheory : WeightFiltrationTheory := by
  have := geoAPI
  have := weightPurity
  have := weightSplitting
  exact WeightSplitting.geoSplit.theory

end OAI.ArithmeticGeometry.Langlands
