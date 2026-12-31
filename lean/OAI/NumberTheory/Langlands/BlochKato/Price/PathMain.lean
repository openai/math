module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PathAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Routes
import OAI.NumberTheory.Langlands.BlochKato.Price.StableClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.KioskClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Limit
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceClosure

namespace OAI.NumberTheory.Langlands.BlochKato.Price

public theorem pathAPI : PathAPI := by
  exact @Bay.paths stabilization kioskAPI inflateAPI ultraAPI

end OAI.NumberTheory.Langlands.BlochKato.Price
