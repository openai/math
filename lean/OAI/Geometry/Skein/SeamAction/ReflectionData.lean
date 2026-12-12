import OAI.CategoryTheory.DG.ShiftedBarComparison
import OAI.Geometry.Skein.Collar.SpanReflection
import OAI.Geometry.Skein.MapsAcrossCuts

/-!
A reflection identifies the western labels with opposite eastern labels in a joint evaluation.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG SpatialAlgebra Collar EnhancedSewing
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open OAI.CategoryTheory.DG.MarkedBimodule OAI.CategoryTheory.DG.ShiftedBarComparison
  OAI.CategoryTheory.DG.MarkedRestriction

variable {D : PhasePair} {m : D.Reflection} {h : PhaseMode}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

structure ReflectionData (m : D.Reflection) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) where
  reflection : Reflection E
  modelComparison : ComparisonSpan (D.globalDiagram h) E
  reversalData : SpanReflection modelComparison (m.mirror h) reflection

variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
variable (E)

abbrev BoundaryPiece.pieceLabel (P : BoundaryPiece Y) (p : SurfacePoints h Y) :=
  MarkedObject E (P.east p)

abbrev BoundaryPiece.pieceCategory (P : BoundaryPiece Y) (p : SurfacePoints h Y) : DGCat :=
  E.obj ctx⟦P.east p⟧

abbrev Cutting.targetCategory (S : Cutting P Q) : DGCat :=
  E.obj ctx⟦S.wholeContext h⟧

abbrev Cutting.domainCategory (_ : Cutting P Q) (p : SurfacePoints h Y) : DGCat :=
  E.obj ctx⟦P.west p, Q.east p⟧

abbrev Cutting.gluingFunctor (S : Cutting P Q) (p : SurfacePoints h Y) :
    S.domainCategory E p ⟶ S.targetCategory E :=
  E.map (S.pair p).erased

variable {E}

abbrev Cutting.splitFunctor (γ : Reflection E) (S : Cutting P Q) (p : SurfacePoints h Y) :
    S.domainCategory E p ⟶ Q.pieceCategory E p ⊗ DGCat.opp.obj (P.pieceCategory E p) :=
  E.splitPartition (ContextPartition.first (P.west p) ctx⟦Q.east p⟧) ≫
    (γ.activePlacementPage P p ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom

namespace ReflectionData

variable (l : ReflectionData m E)

def comparisonFamily (P : BoundaryPiece Y) (p : SurfacePoints h Y) : MarkedBoundary where
  LeftObj := EnhancedSewing.PhasedTangle (endAt P.neg p)
  RightObj := EnhancedSewing.PhasedTangle (endAt P.cell p)
  leftCat := m.diskAction.C (endAt P.neg p)
  rightCat := m.diskAction.C (endAt P.cell p)
  modelCat := P.pieceCategory E p
  Label := P.pieceLabel E p
  leftObj x := P.shiftWest x.wire
  modelObj := MarkedObject.label
  dualOnObjs := P.shiftEast
  duality := P.reversePiece m.diskAction p
  equiv := l.modelComparison.phaseMorphism (P.east p)

def indexedModule (S : Cutting P Q) (p : SurfacePoints h Y) :
    PairRegion (l.comparisonFamily P p) (l.comparisonFamily Q p) where
  PairObj := EnhancedSewing.PhasedTangle (closedSite h S.whole)
  cat := m.diskAction.closedCategory h S.whole
  joint v := gluingSystem.join S.split p v.1 v.2
  jointFunctor := gluingSystem.gluingFunctor m.diskAction S.split p

variable {p : SurfacePoints h Y}

abbrev west (x : P.pieceLabel E p) : MarkedObject E (P.west p) :=
  l.reversalData.west x

def joint (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    MarkedObject E (S.wholeContext h) :=
  ((l.west x).two (S.pair p) y).rewire
    (gluingSystem.join S.split p (P.shiftWest x.wire) y.wire)
    (congrArg (fun t => t.obj (l.west x).wire y.wire) (S.pair_two p))

def inputPair (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (S.domainCategory E p).Obj :=
  (l.west x).both y

lemma splitFunctor (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (S.splitFunctor l.reflection p).obj (l.inputPair S x y) = (y.label, x.label) := by
  have h := MarkedObject.peel_both (l.west x) y
  exact (congrArg (fun v => (v.2, (l.reflection.activePlacementPage P p).obj v.1)) h).trans
    (congrArg (fun z => (y.label, z)) (l.reversalData.activePlacement_west x))

lemma fuse (S : Cutting P Q) (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (S.gluingFunctor E p).obj (l.inputPair S x y) = (l.joint S x y).label := rfl

variable (S : Cutting P Q)

abbrev moduleComparison :
    CategoryTheory.BigradedDG.Morita.Bimodule (m.diskAction.closedCategory h S.whole)
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (S.targetCategory E)) :=
  (l.modelComparison.phaseMorphism (S.wholeContext h)).hom.bimodule

abbrev comparisonLaws : ColumnModule.DerivedEquivalence (l.moduleComparison S) :=
  (l.modelComparison.phaseMorphism (S.wholeContext h)).adjunction

/-- The two maps as exposed to transpose. -/
abbrev IsGluing (φ : S.domainCategory E p ⟶ Q.pieceCategory E p ⊗ DGCat.opp.obj
      (P.pieceCategory E p))
    (ι : S.domainCategory E p ⟶ S.targetCategory E) : Prop :=
  φ = S.splitFunctor l.reflection p ∧ ι = S.gluingFunctor E p

variable {φ : S.domainCategory E p ⟶ Q.pieceCategory E p ⊗ DGCat.opp.obj (P.pieceCategory E p)}
    {ι : S.domainCategory E p ⟶ S.targetCategory E}

lemma exits (r : l.IsGluing S φ ι)
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    φ.obj (l.inputPair S x y) = (y.label, x.label) :=
  (DGCat.obj_congr r.1 _).trans (l.splitFunctor ..)

lemma enters (r : l.IsGluing S φ ι)
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    ι.obj (l.inputPair S x y) = (l.joint S x y).label :=
  (DGCat.obj_congr r.2 _).trans (l.fuse ..)

open Collar.MarkedObject

section

variable {K : Type} (r : l.IsGluing S φ ι)
    (x : K → P.pieceLabel E p) (y : K → Q.pieceLabel E p)

private abbrev leftFamily := l.west ∘ x

private abbrev jointFamily (k : K) := l.joint S (x k) (y k)

private def flows : pairedClasses (l.leftFamily x) y ⟶ (classFamily y).tensor (classFamily x).op :=
  PointedDGCat.strict φ (fun _ => l.exits S r _ _)

private def comparisonOnPairs :
    pairedClasses (l.leftFamily x) y ⟶ classFamily (l.jointFamily S x y) :=
  PointedDGCat.strict ι (fun _ => l.enters S r _ _)

private lemma named_factor
    {A B X Y : DGCat} (s : A ⟶ B ⊗ Y) (t : B ⟶ X) :
    MarkedDG.strict (s ≫ (t ⊗ₘ 𝟙 Y) ≫ (β_ _ _).hom) =
      MarkedDG.strict s ≫ (MarkedDG.strict t ⊗ₘ 𝟙 Y.marked) ≫ MarkedDG.strict (β_ _ _).hom := by
  rw [MarkedDG.strict_comp, MarkedDG.strict_comp, MarkedDG.strict_tensor, MarkedDG.strict_id]

private lemma factor :
    (l.flows S r x y).map =
      (peel (l.leftFamily x) y).map ≫ ((l.reversalData.back x).tensor (𝟙 (classFamily y))).map ≫
        ((classFamily x).op.swap (classFamily y)).map :=
  (congrArg MarkedDG.strict r.1).trans (named_factor ..)

private abbrev pairFamily : PointedDGCat K :=
  (geometricFamily (D.globalDiagram h) (l.leftFamily x)).tensor
    (geometricFamily (D.globalDiagram h) y)

private def viaPair :
    l.pairFamily x y ⟶ geometricFamily (D.globalDiagram h) (l.jointFamily S x y) :=
  PointedDGCat.ofQuasiFunctor (l.pairFamily x y) (gluingSystem.gluingFunctor m.diskAction S.split p)

private lemma via_pair :
    (l.viaPair S x y).map = l.modelComparison.isLocal.phasedBinary (S.pair p).two :=
  (m.diskAction_binary_markedMap (gluingSystem.pair S.split p)).trans
    (congrArg l.modelComparison.isLocal.phasedBinary (S.pair_two p).symm)

private abbrev basedMap :
    MarkedBimodule (l.pairFamily x y) (geometricFamily (D.globalDiagram h) (l.jointFamily S x y)) :=
  (gluingSystem.gluingFunctor m.diskAction S.split p).markedBimodule (l.pairFamily x y).mark

private lemma pull :
    l.basedMap S x y ◆ₛ (l.modelComparison.inducedSpan (l.jointFamily S x y)).hom ≈ₛ
      ((l.modelComparison.inducedSpan (l.leftFamily x)).hom ⊠ₛ
          (l.modelComparison.inducedSpan y).hom) ◆ₛ
      ((peel (l.leftFamily x) y).isEquivalence (l.modelComparison.peel_dk
            (l.leftFamily x) y)).inv ◆ₛ (l.comparisonOnPairs S r x y).markedGraph :=
  ((PointedDGCat.markedGraph_ofQuasiFunctor (l.pairFamily x y)
        (gluingSystem.gluingFunctor m.diskAction S.split p)).symm.comp_right _).trans
    (l.modelComparison.two_phaseMorphism (l.leftFamily x) y (l.jointFamily S x y) (S.pair p)
        (fun _ => rfl)
      (l.viaPair S x y) (l.comparisonOnPairs S r x y) (l.via_pair S x y) (congrArg MarkedDG.strict r.2))

private lemma backdrop :
    FactoredComparison ((l.comparisonFamily P p).leftComparison x)
      ((l.comparisonFamily Q p).rightComparison y)
      (l.modelComparison.inducedSpan (l.jointFamily S x y)).hom (l.basedMap S x y)
      (l.flows S r x y).markedGraph (l.comparisonOnPairs S r x y).markedGraph :=
  of_split (X := classFamily x) (Y := classFamily y)
    (peel (l.leftFamily x) y) (l.reversalData.back x) (𝟙 _)
    ((peel (l.leftFamily x) y).isEquivalence (l.modelComparison.peel_dk (l.leftFamily x) y))
    (l.flows S r x y)
    (l.modelComparison.inducedSpan (l.leftFamily x)).hom
    (l.modelComparison.inducedSpan y).hom
    (l.reversalData.page m x).symm
    (((PointedDGCat.markedGraph_id (classFamily y)).comp_left _).trans (MarkedBimodule.comp_id _))
    (l.factor S r x y)
    (l.pull S r x y)

end

section

variable {n : ℤ} {P₀ : Kernel (Q.pieceCategory E p) (P.pieceCategory E p)}
    (r : l.IsGluing S φ ι)
    (M : CategoryTheory.BigradedDG.Morita.LeftModule (m.diskAction.closedCategory h S.whole))
    (β : ShiftedIso φ ι n P₀ ((l.comparisonLaws S).model M))

abbrev read (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    ShiftedHomologyMap (P₀.C (y.label, x.label))
      (M.c (gluingSystem.join S.split p (P.shiftWest x.wire) y.wire) ()) n :=
  alpha (z := (l.modelComparison.phaseMorphism (S.wholeContext h)).hom)
    (l.comparisonLaws S) (l.modelComparison.phaseMorphism (S.wholeContext h)).hom_pure M β
    (l.joint S x y) (l.inputPair S x y) (l.exits S r x y) (l.enters S r x y)

def jointComparison : FiberComparison (l.indexedModule S p) n P₀.bimodule M where
  fiberMap := l.read S r M β
  bij x y :=
    alpha_bij (z := (l.modelComparison.phaseMorphism (S.wholeContext h)).hom)
      (l.comparisonLaws S) (l.modelComparison.phaseMorphism (S.wholeContext h)).hom_pure M β
      (l.joint S x y) (l.inputPair S x y) (l.exits S r x y) (l.enters S r x y)
      (l.modelComparison.phaseMorphism (S.wholeContext h)).isEquivalence.universalLeft
  comparison x y v := by
    rw [← pairBimodule_eq]
    exact FactoredComparison.toComparison
      (X := classFamily x) (Y := classFamily y) (F := pairedClasses (l.leftFamily x) y)
      (z := (l.modelComparison.inducedSpan (l.jointFamily S x y)).hom)
      (l.comparisonLaws S) (l.modelComparison.inducedSpan (l.jointFamily S x y)).hom_pure M β
      (fun _ => l.exits S r ..) (fun _ => l.enters S r ..)
      (l.backdrop S r x y) v

end

abbrev labelMap (x : MarkedObject E (S.wholeContext h)) :
    (l.moduleComparison S).grassmannH x.wire x.label :=
  (l.modelComparison.phaseMorphism (S.wholeContext h)).hom.mark x

lemma joint_empty {x : P.pieceLabel E p} {y : Q.pieceLabel E p}
    (hx : x.Vacuum) (hy : y.Vacuum) :
    (l.joint S x y).Vacuum :=
  S.pair_empty p (l.reversalData.west_vacuum hx) hy

lemma kappa_cast (x y : P.pieceLabel E p) (a) :
    (l.comparisonFamily P p).mapClass x y a =
      GrassmannH.map (l.modelComparison.transferHomology x y) a := by
  rw [ComparisonSpan.transferHomology_eq]
  rfl

end ReflectionData

variable (E)

def BoundaryPiece.vacuum (P : BoundaryPiece Y) : P.pieceLabel E 0 :=
  (MarkedObject.vac E _ rfl).rewire emptyTangle (ClosedExpression.wire_vac_zero
      (P.east 0) rfl rfl emptyTangle rfl)

def Cutting.vacuum (S : Cutting P Q) : MarkedObject E (S.wholeContext h) :=
  (MarkedObject.vac E _ rfl).rewire emptyTangle (ClosedExpression.wire_vac_zero
      (S.wholeContext h) rfl rfl emptyTangle rfl)

lemma BoundaryPiece.vacuum_empty (P : BoundaryPiece Y) : (P.vacuum E).Vacuum :=
  MarkedObject.vacuum_vac (E := E) _ rfl

lemma Cutting.vacuum_empty (S : Cutting P Q) : (S.vacuum E).Vacuum :=
  MarkedObject.vacuum_vac (E := E) _ rfl

variable {E} {Y' : Manifold.Collars.OrientedManifold 2} {P' Q' : BoundaryPiece Y'}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {p : SurfacePoints h Y} {q : SurfacePoints h Y'}

namespace PieceEmbeddingAt

abbrev mapLabel (f : PieceEmbedding k P P') (hp : PushesMarking k p q)
    (x : P.pieceLabel E p) : P'.pieceLabel E q :=
  x.send (f.route true hp)

abbrev mapCategory (f : PieceEmbedding k P P') (hp : PushesMarking k p q)
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    P.pieceCategory E p ⟶ P'.pieceCategory E q :=
  (f.route true hp).liftToClasses E

lemma mapLabel_vacuum (f : PieceEmbedding k P P')
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    f.mapLabel (PushesMarking.zero k) (P.vacuum E) = P'.vacuum E :=
  MarkedObject.Vacuum.unique (MarkedObject.Vacuum.send _ (P.vacuum_empty E)) (P'.vacuum_empty E)

end PieceEmbeddingAt

variable {S : Cutting P Q} {T : Cutting P' Q'}

namespace CutEmbeddingAt

abbrev move (w : CutEmbedding k S T) (x : MarkedObject E (S.wholeContext h)) :
    MarkedObject E (T.wholeContext h) :=
  x.send (w.route h)

lemma move_vacuum (w : CutEmbedding k S T) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) :
    w.move (S.vacuum E) = T.vacuum E :=
  MarkedObject.Vacuum.unique (MarkedObject.Vacuum.send _ (S.vacuum_empty E)) (T.vacuum_empty E)

abbrev inducedGluingMap (w : CutEmbedding k S T) (R : PhasedCategories) (h : PhaseMode) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.closedCategory h S.whole)
      (R.closedCategory h T.whole) (w.route h).unaryExpression.uno.obj :=
  R.one (w.route h).unaryExpression.uno

variable (E)

abbrev mapPair (w : CutEmbedding k S T) : S.targetCategory E ⟶ T.targetCategory E :=
  (w.route h).liftToClasses E

abbrev mapPairOnSides (w : CutEmbedding k S T) (hp : PushesMarking k p q) :
    S.domainCategory E p ⟶ T.domainCategory E q :=
  E.map ((w.west.route false hp).classArrow.active_pair (w.east.route true hp).classArrow)

end CutEmbeddingAt

namespace ReflectionData

variable (l : ReflectionData m E) (w : CutEmbedding k S T)

lemma inputPair_mapLabel (hp : PushesMarking k p q)
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    (w.mapPairOnSides E hp).obj (l.inputPair S x y) =
      l.inputPair T (w.west.mapLabel hp x) (w.east.mapLabel hp y) :=
  (MarkedObject.both_send (w.west.route false hp) (w.east.route true hp)
    (l.west x) y).trans (congrArg (fun t => MarkedObject.both t _) (l.reversalData.west_send w.west hp x))

lemma joint_mapLabel (hp : PushesMarking k p q)
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) :
    w.move (l.joint S x y) =
      l.joint T (w.west.mapLabel hp x) (w.east.mapLabel hp y) :=
  MarkedObject.ext <|
    (w.pair_act hp (l.west x).closedExpression y.closedExpression).trans
      (congrArg (fun t => (T.pair q).act t _) (congrArg MarkedObject.closedExpression
            (l.reversalData.west_send w.west hp x)))

lemma joint_vacuum (S : Cutting P Q) :
    l.joint S (P.vacuum E) (Q.vacuum E) = S.vacuum E :=
  MarkedObject.Vacuum.unique (l.joint_empty S (P.vacuum_empty E) (Q.vacuum_empty E))
    (S.vacuum_empty E)

open Collar.MarkedObject

private lemma comparisonIso_exists :
    ∃ e : ColumnModule.BaseChangeIso (l.moduleComparison S) (l.moduleComparison T)
      (w.inducedGluingMap m.diskAction h).bimodule (w.mapPair E),
    ∀ x : MarkedObject E (S.wholeContext h),
      ColumnModule.RespectsGenerators e (l.labelMap S x) (l.labelMap T (w.move x))
        ((w.inducedGluingMap m.diskAction h).grassmannMark x.wire) := by

  let x := fun y : MarkedObject E (S.wholeContext h) => y
  exact ColumnModule.baseChangeIso_exists (A := geometricFamily (D.globalDiagram h) x)
    (X := classFamily x)
    (w.inducedGluingMap m.diskAction h) (w.mapPair E) (l.modelComparison.inducedSpan x).hom
    (l.modelComparison.inducedSpan w.move).hom
    (l.modelComparison.send_phaseMorphism (w.route h) x w.move (fun _ => rfl)
      (PointedDGCat.ofQuasiFunctor (geometricFamily (D.globalDiagram h) x) (w.inducedGluingMap m.diskAction h))
      (PointedDGCat.ofQuasiFunctor (classFamily x) (GraphBaseChange.graph (w.mapPair E)))
      (m.diskAction_unary_markedMap _) rfl).symm

def comparisonIso :
    ColumnModule.BaseChangeIso (l.moduleComparison S) (l.moduleComparison T)
      (w.inducedGluingMap m.diskAction h).bimodule (w.mapPair E) :=
  (l.comparisonIso_exists w).choose

lemma comparisonIso_aligned (x : MarkedObject E (S.wholeContext h)) :
    ColumnModule.RespectsGenerators (l.comparisonIso w) (l.labelMap S x) (l.labelMap T (w.move x))
      ((w.inducedGluingMap m.diskAction h).grassmannMark x.wire) :=
  (l.comparisonIso_exists w).choose_spec x

lemma lamps
    (f : PieceEmbedding k P P') (hp : PushesMarking k p q)
    {K : Type} (x : K → P.pieceLabel E p) :
    (m.diskAction.one (f.route true hp).unaryExpression.uno).markedBimodule
      (geometricFamily (D.globalDiagram h) x).mark ◆ₛ
        (l.comparisonFamily P' q).rightComparison (f.mapLabel hp ∘ x) ≈ₛ
      (l.comparisonFamily P p).rightComparison x ◆ₛ
        (GraphBaseChange.graph (f.mapCategory hp E)).markedBimodule (classFamily x).mark :=
  ((PointedDGCat.markedGraph_ofQuasiFunctor (geometricFamily (D.globalDiagram h) x)
        (m.diskAction.one (f.route true hp).unaryExpression.uno)).symm.comp_right
      ((l.comparisonFamily P' q).rightComparison (f.mapLabel hp ∘ x))).trans <|
    (l.modelComparison.send_phaseMorphism (f.route true hp) x (f.mapLabel hp ∘ x) (fun _ => rfl)
      (PointedDGCat.ofQuasiFunctor (geometricFamily (D.globalDiagram h) x)
          (m.diskAction.one (f.route true hp).unaryExpression.uno))
      (PointedDGCat.ofQuasiFunctor (classFamily x) (GraphBaseChange.graph (f.mapCategory hp E)))
      (m.diskAction_unary_markedMap _) rfl).trans <|
      (PointedDGCat.markedGraph_ofQuasiFunctor (classFamily x) (GraphBaseChange.graph
            (f.mapCategory hp E))).comp_left _

end ReflectionData

end

end OAI.Geometry.Skein.SeamAction
