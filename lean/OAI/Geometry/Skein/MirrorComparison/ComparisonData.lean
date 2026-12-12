import OAI.CategoryTheory.DG.RepresentationTransfer
import OAI.Geometry.Skein.GradedMarkings

/-!
The comparison criterion combines a marking, a grading and a compatible realization of reflected
objects.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift OAI.CategoryTheory.DG.TotalRepOver

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

variable {W : FramedDiagram h Y} {t : ComparisonSpan W}

abbrev CommonTarget.pairedMap (k : CommonTarget t) :
    MirrorComparison.paired t.E ⟶ tensorDiagram k.T k.T.opp :=
  splitPair t.E ≫ tensorDiagramMap k.positiveMap k.negativeMap.transposeOpp'

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}

/-- End of the marked comparison. -/
abbrev TargetMarking (r : Mirror F) (k : CommonTarget t) :=
  MirrorComparison.Marking r t k.pairedMap k.T.diagonal.reduce

def HasComparisonData (e : CupCap.CupSystem r) (b : CompatibleComparison t (mirrorIso Y r)) :
    Prop :=
  ∃ (s : ReflectedComposition.ArityRecursion h Y) (k : MarkingData t.E) (w : QuantumGrading h Y),
    s.recursion.IsBicartesian k.K.total.activeCat ∧
    ∃ (m : SourceMarking r t k w) (n : TargetMarking r b.toCommonTarget),
      TransportedMarks m e ∧ LiftedMarks n b ∧ MarkedComparison.IsEquivalent (markedComparisonOf m)
        (markedComparisonOf n)

end

end OAI.Geometry.Skein.MirrorComparison
