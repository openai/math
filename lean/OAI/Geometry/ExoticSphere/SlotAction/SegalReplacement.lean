import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.SplitDiagram.MatchingResolution
import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators

/-!
A Segal diagram admits a weakly equivalent replacement with the required tensor decompositions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory Limits MonoidalCategory

variable [CofCategory DGCat] [MatchingAcyclicity DGCat]
variable [PreservesFiniteLimits (colim (J := ℕ) (C := DGCat))]
variable [PreservesColimitsOfShape ℕ (tensor DGCat)]

attribute [local irreducible] SplitDiagram.resolveDiagram SplitDiagram.resolutionUnit etaPerf Perf

theorem hasSegalReplacements : HasSegalReplacements := by
  constructor
  intro X h
  refine ⟨{
    Y := (SplitDiagram.resolveDiagram _ etaPerf).obj X
    f := (SplitDiagram.resolutionUnit etaPerf).app X
    weakEquivalence := SplitDiagram.weakEq_resolutionUnit etaPerf DGCat.weakEq_etaPerf h
    fullyFaithfulSurjSplits := ?_
    perfectClosed := ?_
  }⟩
  · intro x y z p q cut
    have t := (SplitDiagram.acyclicMatching_resolveDiagram etaPerf X).split cut
    exact ⟨(DGCat.dk_trivialFib t).1, ((DGCat.trivialFib_iff _).mp t).1⟩
  · intro c
    apply SplitDiagram.resolveDiagram_single etaPerf DGCat.weakEq_etaPerf h
      (fun A => A.bundled.IsComplete) DGCat.moritaComplete_perf (fun _ _ _ t => (DGCat.dk_trivialFib t).moritaComplete)
      (fun _ _ _ w => DGCat.MoritaEquivalence.moritaComplete w)
    change Nat.card (Fin 1) = _
    simp

end SlotAction

end

end OAI.Geometry.ExoticSphere
