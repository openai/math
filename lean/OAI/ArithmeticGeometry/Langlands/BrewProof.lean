module

public import OAI.NumberTheory.Langlands.Brew
import OAI.NumberTheory.Langlands.UFrame.Running
import OAI.NumberTheory.Langlands.UFrame.Rich
import OAI.NumberTheory.Langlands.UFrame.Clear
import OAI.NumberTheory.Langlands.ULProof

/-!
# Brewing clouds, proof
-/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

public theorem brew_proof [Serre.Available.{0}] : Brew := by
  have := depthStepping.{0,0}
  refine ⟨?_, ?_, ?_⟩
  · exact UFrame.jar_rich
  · exact fun U P => ⟨U.jar_fraction P⟩
  · intro _ U P
    have := U.jar_rich P
    have : U.JarFractions P := ⟨U.jar_fraction P⟩
    exact U.jarRunning_exists P

end OAI.ArithmeticGeometry.Langlands
