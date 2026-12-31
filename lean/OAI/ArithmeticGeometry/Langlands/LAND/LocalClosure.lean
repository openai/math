module

public import OAI.ArithmeticGeometry.Langlands.LAND.LocalAPI.LocalAPI
import OAI.ArithmeticGeometry.Langlands.LAND.Local.Assembly
import OAI.ArithmeticGeometry.Langlands.LAND.Local.HorizonExists
import OAI.NumberTheory.Langlands.LMS.SceneClosure
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.Arrows.Scene.ArrowClosure
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-! # Closure: local extraction -/

namespace OAI.ArithmeticGeometry.Langlands.LAND

open Geometry.Langlands NumberTheory.Langlands

attribute [local instance]
  recognitionAPI Arrows.Scene.indicatorTheorem LMS.sceneTheory LMS.vLimitTheory
  HasWireExtensions.proved HasWireRealizations.proved Local.hasHorizons

public theorem localAPI [Serre.Available.{0}] [LMS.RevalueAPI.{0}] : LocalAPI := by
  exact Local.assembly

end OAI.ArithmeticGeometry.Langlands.LAND
