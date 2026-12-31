module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Hom
import OAI.NumberTheory.Langlands.Arrows.BridgeProof
import OAI.NumberTheory.Langlands.Arrows.Scene.IndicatorProof
import OAI.NumberTheory.Langlands.Arrows.Scene.WindowProof
import OAI.NumberTheory.Langlands.Arrows.Scene.LiftProof
import OAI.NumberTheory.Langlands.LampProof

/-!
# Closure: arrow realization
-/

public section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

attribute [local instance] bridge lampAPI

theorem indicatorTheorem : IndicatorTheorem := indicatorProof

theorem windowTheorem : WindowTheorem := windowProof

theorem liftTheorem : LiftTheorem := liftProof

end OAI.NumberTheory.Langlands.Arrows.Scene
