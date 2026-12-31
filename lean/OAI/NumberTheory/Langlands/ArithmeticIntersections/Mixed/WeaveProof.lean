module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Thread
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Inundate

/-!
# Assembly from gate and trial laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith First Gate

theorem weaveProof [HaveSun] {B : Base} [B.Valid] {T : PlaceTower}
    {C : GField → ℝ} {o : OrdFrame} {D : BX.Ordinary B T C o}
    {M : Machine o T} {P : Pool B} {a : Marking B}
    [BoxBranchAPI] [StairAPI] [Gate.API]
    [WidthTheory] [ResonanceTheory] [HaveGroupingKit]
    [Avg.HubAPI] [Agg.API] [HubTransferAPI] [HighAPI]
    [TrialProject] [TrialAverage] [TrialTransfer] [Marking.TransportAPI] [Base.ConstPathsAPI]
    (hd : D.Correct) (h : M.Launch (press D) D.screen)
    (g : P.Gathers) (ha : a ∈ P) (hj : Marking.Joint (D.marking ⊔ a)) :
    P.Spools T :=
  thread (offer_neutrals h.offer) g (inundated_of_berth fun k _ =>
    berth hd h g ha hj k (by positivity))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
