module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.BlochKato.LocalZero.LocalZeroAPI
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.Mixed.Central

/-!
Final closure, via WD local purity.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Period.Canonical

open scoped LocalWD.Canonical

public theorem localZero : LocalZero := by
  have := geoAPI
  have := weightPurity
  have := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.weightMonodromy
  have := WD.pureTheory
  exact Mixed.zero

end OAI.NumberTheory.Langlands.BlochKato
