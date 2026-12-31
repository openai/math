module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.ArithmeticGeometry.Langlands.PurityClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal

/-!
Final closure, via `OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure`,
`OAI.ArithmeticGeometry.Langlands.PurityClosure` and P7.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticGeometry.Langlands

open scoped Period.Canonical

public theorem geoAPI : GeoAPI := by
  exact Geo.Canonical.geometric

public theorem weightPurity : GeoWeightPurity := by
  have := geoAPI
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.goodPrimeTheorem
  exact geoWeightPurity

end OAI.NumberTheory.Langlands.BlochKato
