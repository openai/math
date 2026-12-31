module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Horizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.LampWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas.GenericEmbedding
public import OAI.NumberTheory.Langlands.ModelProperties

/-! # Existence via wire realization -/

public section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open Geometry.Langlands NumberTheory.Langlands
open ArithmeticIntersections.Linearize Arrows

theorem hasHorizons [RecognitionAPI.{0}] [Scene.IndicatorTheorem] [LMS.SceneTheory]
    [HasWireRealizations.{0}] : HasHorizons where
  exists_horizon M _ := by
    obtain ⟨W, _, _, T, -⟩ := atlas_exists M.far
    obtain ⟨m⟩ := (inferInstance : Nonempty W.Model)
    exact ⟨⟨m.cat, m.wire, (T.push m.cut).len_eq, (T.push m.cut).embedding⟩⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Local
