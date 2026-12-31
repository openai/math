module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WingAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Chime
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WingProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.ClawsClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.RealizerClosure

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

public theorem wing : Wing := by
  exact wing_of claws

public theorem amber : Amber := by
  exact amber_of claws

public theorem chime : Chime := by
  exact @chime_of claws Price.TwoPositions.realization Price.phaseAPI

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
