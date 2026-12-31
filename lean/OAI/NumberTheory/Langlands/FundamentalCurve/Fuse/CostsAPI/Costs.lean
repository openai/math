module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Premium
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostW
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadAPI.Pad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
# Thin fusion premium costs (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem CostsAPI.proved : CostsAPI := by
  refine ⟨?_⟩
  intro R _ P L A B ha hb D X u v hv
  have := PadAPI.proved
  have := EvalRank.proved
  have := SlopeTensor.proved R
  have := SpCylAPI.proved
  exact (PadAPI.pad ha).costs (PadAPI.pad hb) X u hv

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
