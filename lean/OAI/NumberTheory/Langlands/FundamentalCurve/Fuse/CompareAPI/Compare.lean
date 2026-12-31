module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Map
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Compose
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Change
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.BridgeAPI.Bridge
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadAPI.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostsAPI.Costs
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-!
# Compare (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem CompareAPI.proved : CompareAPI := by
  have := PadAPI.proved
  have := CostsAPI.proved
  have := rectangleTheory
  have := KernelAPI.proved
  exact {
    toBridgeAPI := BridgeAPI.proved
    changeMap ha hb ha' hb' α β :=
      (PadAPI.pad ha).change (PadAPI.pad hb) (PadAPI.pad ha') (PadAPI.pad hb') α β
    comp ha hb _ _ _ _ _ _ hd he hx hy hle _ _ :=
      (PadAPI.pad ha).compose (PadAPI.pad hb) hd he hx hy hle
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
