module

public import OAI.ArithmeticGeometry.Langlands.LAND.BeamAPI
import OAI.ArithmeticGeometry.Langlands.LAND.BeamClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands ArithmeticIntersections

public theorem shines [Serre.Available.{0}] : Shines := by
  exact @shines_of _ rankQuotients HasWireRealizations.proved Measurements.pairAPI

end OAI.ArithmeticGeometry.Langlands.LAND
