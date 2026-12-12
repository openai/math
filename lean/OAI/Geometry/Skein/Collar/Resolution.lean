import OAI.CategoryTheory.DG.MarkedAdjunctions
import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.SeamGrammar.Excision

/-!
Level excision and marked duality give a resolution of the class diagram. Morita invariance
transfers the resolution to the completed diagram.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory

variable {h : PhaseMode} {E G : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

lemma ComparisonSpan.generate {F : SpatialAlgebra.GlobalDiagram h} (S : ComparisonSpan F E)
    (a : BoundaryColor h) :
    (E.obj ctx⟦a⟧).bundled.Generates (fun x : MarkedObject E a => x.label) :=
  fun M hM => (S.dk_toClasses a).morita.2 M (fun x => hM (ClosedExpression.markedObject x E))

namespace EquivariantModel
open Skein CylinderMovie

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)

lemma resolves {K : BallOperations} [HasMovieOperations] [CylinderReparam.IntervalOperations]
    (e : CollaredCut.Excises (SpatialAlgebra.labelledDiagram (S.globalDiagram h)).activeCat)
    {T : MovieEvaluation K (M.classDiagram h)} (k : T.HasDuals) : SatisfiesExcision
      (M.classDiagram h) where
  segal _ _ _ _ _ c := DGCat.DKEquivalence.morita (M.segalClasses h c)
  rigidIntervals _ := k.rigid (fun _ _ => (M.comparisonSpan h).generate _)
  excises s := HeightDiagram.excises s (M.comparisonSpan h) e

end EquivariantModel

end

end OAI.Geometry.Skein.Collar
