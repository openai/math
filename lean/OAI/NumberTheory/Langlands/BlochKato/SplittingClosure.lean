module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.VanishingClosure
import OAI.NumberTheory.Langlands.BlochKato.Mixed.NV
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.GeoProof

/-!
Final closure, via NonnegativeVanishing.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Period.Canonical

open scoped LocalWD.Canonical

public theorem weightSplitting : WeightSplitting := by
  have := geoAPI
  have := nonnegativeVanishing
  exact Mixed.split

end OAI.NumberTheory.Langlands.BlochKato
