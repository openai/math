module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Assemble
import OAI.Combinatorics.Langlands.FlagLayerClosure
import OAI.NumberTheory.Langlands.LMS.GridClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.Arrows.Scene.ArrowClosure
import OAI.NumberTheory.Langlands.LMS.SceneClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.UpgradeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Closure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Combinatorics.Langlands Geometry.Langlands

public theorem linearizeAPI : LinearizeAPI := by
  exact @linearizeAPI_of flagLayerTheorem LMS.haveGrid LMS.haveHeight LMS.jTheory
    Arrows.Scene.indicatorTheorem LMS.sceneTheory upgradeAPI Elim.wrapAPI
    HasWireRealizations.proved Split.law recognitionAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
