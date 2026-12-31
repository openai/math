module

public import OAI.NumberTheory.Langlands.BlochKato.SalvageAPI
import OAI.NumberTheory.Langlands.BlochKato.Weave.Ferry

/-!
# Salvage closure (P9 D8)
-/

namespace OAI.NumberTheory.Langlands.BlochKato

public theorem World.salvageAPI : World.SalvageAPI := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hv d _ _ a b l r e f
  exact Weave.makes_ferry hu hv d a b l r e f


end OAI.NumberTheory.Langlands.BlochKato
