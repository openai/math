import OAI.Geometry.Skein.ActionWithDuality
import OAI.Geometry.Skein.SeamAction.Sewing

/-!
The compatible pairing data of a seam action give a sewing action.
-/

/-! Apply linear transpose simultaneously over all spans and changes to produce a
`SewingAction`. -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open SpatialAlgebra EnhancedSewing Collar OAI.CategoryTheory.DG
open _root_.CategoryTheory hiding Arrow

namespace ActionAndDuality

variable [HasTransposition]
  {D : PhasePair} {h : PhaseMode} {m : D.Reflection}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {K : PathRepFunctor}
  (g : ActionAndDuality E K)
  (l : ReflectionData m E)
  (r : g.reflection = l.reflection)
  {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  (S : Cutting P Q)

/-- `KernelCorrespondence` on each span. -/
def pairingData :
    KernelCorrespondence (m.diskAction.closedCategory h S.whole) positiveCount (P.front E)
      (Q.front E) where
  modelCat := S.targetCategory E
  algebraDiagram := _
  algebraRep := (S.cutDiagram E).algebraRep K
  moduleDiagram := (S.cutDiagram E).moduleDiagram
  transposition := g.dualityTransposition S
  solution := (g.good S).equivalenceData
  bimodule := l.moduleComparison S
  equivalenceData := l.comparisonLaws S

omit [HasTransposition] in
include r in
lemma counter (p : SurfacePoints h Y) :
    l.IsGluing S ((g.dualityTransposition S).split.atVertex p) ((g.dualityTransposition S).cocone.leg p) :=
  ⟨(g.splitFunctor S p).trans (congrArg (fun k => S.splitFunctor k p) r), g.gluingFunctor S p⟩

variable {p : SurfacePoints h Y}

def test (x : P.pieceLabel E p) (y : Q.pieceLabel E p)
    (z : MarkedObject E (S.wholeContext h)) (e : l.joint S x y = z) :
    (g.pairingData l S).FiberMark p z.wire (y.label, x.label) where
  diagramObj := l.inputPair S x y
  modelObj := z.label
  mark := l.labelMap S z
  pure := (l.modelComparison.phaseMorphism (S.wholeContext h)).hom_pure z
  universal := (l.modelComparison.inducedSpan (fun _ : Unit => z)).isEquivalence.universalLeft
  split := l.exits S (g.counter l r S p) x y
  join := (l.enters S (g.counter l r S p) x y).trans (congrArg MarkedObject.label e)

section
variable {M : S.WholeModule m.diskAction h} {U : SegalKernel (Q.front E) (P.front E)}
  (s : (g.pairingData l S).Corresponds M U)

include r in
lemma pairingData_counter (p : SurfacePoints h Y) :
    l.IsGluing S ((g.pairingData l S).transposition.split.atVertex p)
      ((g.pairingData l S).transposition.cocone.leg p) :=
  g.counter l r S p

def jointAction (p : SurfacePoints h Y) :
    ShiftedBarComparison.FiberComparison (l.indexedModule S p) (positiveCount p)
      (SegalKernel.bimoduleAt U (.one p)) M :=
  l.jointComparison S (P₀ := (SegalRep.raw U).atVertex p) (g.pairingData_counter l r S p) M
    (s.shiftedIso p)

lemma announced (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (g.jointAction l r S s p).fiberMap x y = s.alpha (g.test l r S x y _ rfl) := rfl

end

section
variable {Y' : Manifold.Collars.OrientedManifold 2} {P' Q' : BoundaryPiece Y'}
  {k : Manifold.Collars.OrientedEmbedding Y Y'}
  {S} {T : Cutting P' Q'} (w : CutEmbedding k S T) {j : SurfacePoints h Y → SurfacePoints h Y'}
  (t : PushesMarkings k id id j)

def link :
    KernelCorrespondence.BaseChange (g.pairingData l S) (g.pairingData l T)
      (w.inducedGluingMap m.diskAction h).bimodule
      (w.west.moduleAction t E true) (w.east.moduleAction t E true) where
  modelMap := w.mapPair E
  bimoduleSquare := l.comparisonIso w
  change := g.change w t
  translation := (g.change w t).changeEquiv (g.pairingData l S).solution (g.pairingData l T).solution

lemma link_pair (p : SurfacePoints h Y) :
    (g.link l w t).change.moduleMap.atVertex p = w.mapPairOnSides E (t p) :=
  g.change_vertex w t p

set_option maxHeartbeats 900000 in
lemma adapt
    {x : P.pieceLabel E p} {y : Q.pieceLabel E p} {z : MarkedObject E (S.wholeContext h)}
    {x' : P'.pieceLabel E (j p)} {y' : Q'.pieceLabel E (j p)} {z' : MarkedObject E
        (T.wholeContext h)}
    {q : (w.inducedGluingMap m.diskAction h).bimodule.grassmannH z.wire z'.wire}
    (e : l.joint S x y = z) (e' : l.joint T x' y' = z')
    (hx : w.west.mapLabel (t p) x = x')
    (hy : w.east.mapLabel (t p) y = y')
    (hq : HEq ((w.inducedGluingMap m.diskAction h).grassmannMark z.wire) q) :
    (g.link l w t).CompatibleMarks (g.test l r S x y z e) (g.test l r T x' y' z' e') q := by
  subst x' y' z
  cases (l.joint_mapLabel w (t p) x y).trans e'
  cases eq_of_heq hq
  exact {
    slot_eq := rfl
    diagramObj_eq := (DGCat.obj_congr (g.link_pair l w t p) (g.test l r S x y _ rfl).diagramObj).trans
      (l.inputPair_mapLabel w (t p) x y)
    modelObj_eq := rfl
    aligned := heq_of_eq (l.comparisonIso_aligned w (l.joint S x y))
  }

end

def sewingAction : SewingAction m E where
  toReflectionData := l
  segal P := P.moduleAction_segal g.compatible.segal true
  pairingData S := g.pairingData l S
  test S := g.test l r S
  jointAction S := g.jointAction l r S
  announced S _ _ s _ x y := g.announced l r S s x y
  link w _ t := g.link l w t
  adapt w _ t := g.adapt l r w t

end ActionAndDuality

end

end OAI.Geometry.Skein.SeamAction
