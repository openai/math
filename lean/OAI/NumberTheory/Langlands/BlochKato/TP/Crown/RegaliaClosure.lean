module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Triumph
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

public theorem regalia : Regalia True := by
  apply royal.reflect
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ R _
  exact (treasury R).palette

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
