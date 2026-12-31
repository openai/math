module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse

import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HFinish
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.LocalGalois

/-! Hasse descent. -/

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

public theorem hasseTheorem : HasseTheorem := by
  have := PNT.indexBound
  have := CFT.localFormation
  have := CFT.brauerInjection
  exact @Hasse.conclude _ _ (@Place.isGalois_map)

end OAI.NumberTheory.Langlands.BlochKato.Poly
