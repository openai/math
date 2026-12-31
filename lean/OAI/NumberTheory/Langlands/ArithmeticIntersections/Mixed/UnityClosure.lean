module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DeformProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure

/-! Deformation closure at a joint marking. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith

public theorem unified [LMS.RevalueAPI.{0}] {B : Base} [B.Regular] [Full B.R]
    {s : Spindle B.R} {d : Flow B s} {T : PlaceTower}
    (hd : d.Good T) (hs : s.Valid B.pal Set.univ 1)
    {M : Marking B} (hm : d.marking T ≤ M) : d.Unified M := by
  have := haveGroupingKit
  have := HaveCanSpec.proved
  have := EvalRank.proved
  have := boxBranchAPI
  exact hd.unified hs hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
