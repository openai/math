module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.ClawsLaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.ClawsProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.RealizerClosure

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

public theorem claws : Claws := by
  exact claws_of whiskers Price.TwoPositions.realization

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
