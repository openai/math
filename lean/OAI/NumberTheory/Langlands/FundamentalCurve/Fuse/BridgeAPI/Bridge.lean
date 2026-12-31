module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Slide
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadAPI.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostsAPI.Costs
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-!
# Bridge (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem BridgeAPI.proved : BridgeAPI := by
  have := PadAPI.proved
  have := CostsAPI.proved
  have := rectangleTheory
  have := KernelAPI.proved
  exact {
    sheet ha hb := (PadAPI.pad ha).sheetLaws (PadAPI.pad hb)
    win ha hb := (PadAPI.pad ha).winLaws (PadAPI.pad hb)
    mix ha hb := (PadAPI.pad ha).mixLaws (PadAPI.pad hb)
    tr ha hb _ _ := (PadAPI.pad ha).trLaws (PadAPI.pad hb)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
