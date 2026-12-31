module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.ArrowClosure
import OAI.NumberTheory.Langlands.Arrows.Scene.SolarProof
import OAI.NumberTheory.Langlands.Arrows.AtlasProof
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.Prism.PrismLayer

/-!
# Closure: arithmetic bridge
-/

public section

namespace OAI.NumberTheory.Langlands.Arrows

open Geometry.Langlands

theorem Scene.solarTheorem : Scene.SolarTheorem := by
  let := recognitionAPI.{0}
  constructor
  intro C S T _ R g w
  apply Scene.Solar.laws_of_rect
  intro X u a b h y l k
  rw [Prism.J_ind _ h l k]
  exact add_comm _ _

theorem atlasTheorem : AtlasTheorem := by
  let := Scene.windowTheorem
  let := Scene.indicatorTheorem
  let := Scene.solarTheorem
  exact atlasProof

end OAI.NumberTheory.Langlands.Arrows
