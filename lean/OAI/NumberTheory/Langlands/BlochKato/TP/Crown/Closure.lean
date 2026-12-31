module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

public theorem coronation : Coronation := by
  apply royal.wins
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ R _
  exact (treasury R).production

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
