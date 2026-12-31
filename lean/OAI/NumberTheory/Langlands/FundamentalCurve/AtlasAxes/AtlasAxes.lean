module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductAtlasAxes
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasCells
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMeshClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope.Simultaneous

/-! # Closure: AtlasAxes -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem AtlasAxes.proved : AtlasAxes := by
  let := haveMesh
  let := HaveTapeTransfer.proved
  let := Arith.HaveTiltTrick.proved
  let := modesTheory
  let := HaveRestoration.proved
  exact atlasAxes_via SimultaneousScope.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
