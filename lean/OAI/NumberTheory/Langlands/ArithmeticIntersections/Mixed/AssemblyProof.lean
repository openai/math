module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AssemblyAPI.AssemblyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WeaveProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.LaunchAPI.LaunchAPI

/-!
# Assembly from live dock availability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith First

theorem assembly [BoxBranchAPI] [StairAPI] [Gate.API] [LaunchAPI]
    [WidthTheory] [ResonanceTheory] [HaveGroupingKit]
    [Avg.HubAPI] [Agg.API] [HubTransferAPI] [HighAPI]
    [TrialProject] [TrialAverage] [TrialTransfer] [Marking.TransportAPI] [Base.ConstPathsAPI] :
    AssemblyAPI where
  weave := by
    intro _ B _ T C o D P m h
    let := h.mirror
    let := h.lift
    obtain ⟨_,launch⟩ := LaunchAPI.machine D.lift D.screen h.screen
    exact weaveProof h launch

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
