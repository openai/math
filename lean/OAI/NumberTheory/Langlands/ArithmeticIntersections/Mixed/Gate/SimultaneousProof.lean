module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.SimultaneousAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.TailProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.InkJoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Flow
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.BasePaths
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemRestrictionProof

/-!
# Live ink on any valid dock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open ArithmeticGeometry.Langlands

open Arith First

theorem api [Marking.FlueAPI] [Digit.API] [BoxBranchAPI] [ShowsAPI] [WithLine]
    [Rack.DeleteAPI.{0,0}] [Rack.TransferAPI.{0,0}] [Rack.NatTransferWorks.{0,0}]
    [GoodModelAPI] [HaveGroupingKit] [EvalRank]
    [EvalConvolution] [SampleAPI] [Jensen.PrimitiveWorks.{0,0}] : API where
  live := by
    intro _ B _ T k z hz m n joint lift
    refine ⟨_, ink_joint z.r (m := fun _ => z.D.marking ⊔ m) (fun _ => joint),
      le_ink (fun _ => le_sup_right) lift, ?_⟩
    intro p F s hs
    have hx : 0 < z.d.X.rank :=
      calc
        0 < z.W.w := hz.width
        _ = _ := (hz.hub.works.rank.trans (one_mul _)).symm
    let : SystemGrouping B.R := SystemGrouping.of_grouping
    refine ⟨_, hs.trial ?_ (joint.mono le_sup_left) hx le_sup_left⟩
    apply hs.tail
    intro v e he w
    exact w.picks (r := fun _ => B.place (T.K k) (.finite v.val))
      (z.r.place _ _) (fun _ => B.subsector_prime v.prop) he

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
