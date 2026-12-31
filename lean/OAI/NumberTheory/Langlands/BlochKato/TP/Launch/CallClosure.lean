module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.CallAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CallProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RectClosure

/-! Closure of the globe lift principle via HaveRect. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

public theorem calls : CallAPI := by
  exact @liftCalls Studio.haveRect

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
