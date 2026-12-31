module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.CentralLocalAPI
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Central
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.LocalZeroClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.ArithmeticGeometry.Langlands.Mono

/-!
Final closure, via negative-weight LocalZero.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Period.Canonical

public theorem centralLocal : CentralLocal := by
  have := geoAPI
  have := localZero
  exact Mixed.central

end OAI.NumberTheory.Langlands.BlochKato
