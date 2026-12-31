module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Product
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.PairG
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.PairW
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadAPI.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostsAPI.Costs
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-!
# Product (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem ProductAPI.proved : ProductAPI := by
  have := PadAPI.proved
  have := CostsAPI.proved
  have := rectangleTheory
  have := KernelAPI.proved
  exact {
    generic ha hb _ _ _ _ hd hm _ _ hu hv :=
      (PadAPI.pad ha).pairing (PadAPI.pad hb) hd hm hu hv
    window ha hb _ _ _ _ hd hm _ _ hu hv p _ _ hab :=
      (PadAPI.pad ha).pairingW (PadAPI.pad hb) hd hm hu hv hab
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
