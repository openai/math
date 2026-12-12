import OAI.Geometry.ExoticSphere.Annulus.DiskGenerators
import OAI.Geometry.ExoticSphere.Annulus.PlateComparison
import OAI.Geometry.ExoticSphere.Annulus.UnaryDiagrams
import OAI.Geometry.ExoticSphere.PageCuts.SeamSlices
import OAI.Geometry.Skein.CutNaturality

/-!
Compare the corners of a cut using the two unary boundary placements and their naturality under
changes of labels.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Geometry.ExoticSphere.Annulus.ParallelCores.PlanarLines
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory Category
open Decomposition Skein.SpatialAlgebra Skein.EnhancedSewing Skein.SeamAction Skein.Collar PageCuts

section
variable {h : PhaseMode} {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}

private lemma throughPair {A B C X Y Z : MarkedDG}
    {a : A ⟶ X} {b : B ⟶ Y} {c : C ⟶ Z}
    {p : A ⟶ B} {q : B ⟶ C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (u : NaturallyIso (p ≫ b) (a ≫ f)) (v : NaturallyIso (q ≫ c) (b ≫ g)) :
    NaturallyIso ((p ≫ q) ≫ c) (a ≫ f ≫ g) := by
  rw [assoc]
  refine (v.pre p).trans ?_
  rw [← assoc, ← assoc]
  exact u.post g

lemma naturallyIso_cancel {A X Y : MarkedDG} {a : A ⟶ X} {f g : X ⟶ Y}
    (ha : DKEquivalence a) (h : NaturallyIso (a ≫ f) (a ≫ g)) : NaturallyIso f g := by
  obtain ⟨r, -, u, -⟩ := backExists ha
  have uf := u.post f
  have ug := u.post g
  rw [assoc, id_comp] at uf ug
  exact uf.symm.trans ((h.pre r).trans ug)

lemma slash_naturallyIso (s : ComparisonSpan F E)
    {a a' b b' : BoundaryColor h}
    {t : UnaryExpression a b} {v : UnaryExpression a' b'} {p : UnaryEmbedding a a'}
      {q : UnaryEmbedding b b'}
    (h : CommutesWithEmbedding t v p q) :
    NaturallyIso (actualFunctor F t ≫ actualFunctor F q.unaryExpression)
      (actualFunctor F p.unaryExpression ≫ actualFunctor F v) := by
  have e :
      printedFunctor E t ≫ printedFunctor E q.unaryExpression = printedFunctor E p.unaryExpression ≫
        printedFunctor E v := by
    unfold printedFunctor; rw [←strict_comp, ←strict_comp, h.map E]
  obtain ⟨f, d, u, -⟩ := exists_unaryComparisonFamily s
  apply naturallyIso_cancel (d a)
  refine (throughPair (u t) (u q.unaryExpression)).symm.trans ?_
  rw [e]
  exact throughPair (u p.unaryExpression) (u v)

lemma unaryOp_eq {a b : BoundaryColor h} (p : UnaryEmbedding a b) :
    Skein.PhasedTangle.phasedUnary p.unaryExpression.uno = p.compatibleEmbeddings.op :=
  p.unaryExpression.uno_placement p p.placement.format rfl trivial rfl

end

variable {L : EndpointPairings} {C C' : SeparatingDiagram L}
variable {F : GlobalDiagram .bare} {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}

structure StackingDiagram where
  A (ν μ : Bool) : BoundaryColor .bare
  side (d ν : Bool) : BoundaryColor .bare
  v (d ν) : ClosedExpression (side d ν)
  toSide (d ν μ) : UnaryExpression (A ν μ) (side d (outRow d ν μ))
  Z : BoundaryColor .bare
  i : UnaryExpression (side true false) Z
  j : UnaryExpression (side false true) Z

def StackingDiagram.unaryDiagram (x : StackingDiagram) : UnaryDiagram .bare where
  A := x.A false true
  X := x.side true false
  Y := x.side false true
  Z := x.Z
  s := x.toSide true false true
  t := x.toSide false false true
  x := x.v true false
  y := x.v false true
  i := x.i
  j := x.j

def StackingDiagram.stackingCategories (x : StackingDiagram) (F : DiagramRealization .bare) :
    StackingCategories where
  A ν μ := F.onSite (x.A ν μ)
  side d ν := F.onSite (x.side d ν)
  v d ν := F.onLabel (x.v d ν)
  serve d ν μ := F.onPlacement (x.toSide d ν μ)
  Z := F.onSite x.Z
  boundaryObject ν := cond ν (x.unaryDiagram.exec F).stop (x.unaryDiagram.exec F).start

structure StackingDiagramMap (x y : StackingDiagram) where
  act (ν μ) : UnaryExpression (x.A ν μ) (y.A ν μ)
  shift (d ν) : UnaryExpression (x.side d ν) (y.side d ν)
  stackHom : UnaryExpression x.Z y.Z

namespace StackingDiagramMap
variable {x y : StackingDiagram} (p : StackingDiagramMap x y)

def diagramMap : DiagramMap x.unaryDiagram y.unaryDiagram :=
  ⟨p.act false true, p.shift true false, p.shift false true, p.stackHom⟩

def realizedStackingMap (F : DiagramRealization .bare) :
    StackingMap (x.stackingCategories F) (y.stackingCategories F) where
  act ν μ := F.onPlacement (p.act ν μ)
  onSide d ν := F.onPlacement (p.shift d ν)
  stackHom := F.onPlacement p.stackHom

private lemma convert (k : DiagramRealization .bare) : PreservesCalibration (p.diagramMap.exec k) →
    PreservesCalibration (p.realizedStackingMap k).squareMap := id

lemma preservesCalibration [BarBaseChange] (s : ComparisonSpan F E) (v : p.diagramMap.Valid E) :
    PreservesCalibration (p.realizedStackingMap (diagramRealization F)).squareMap :=
  convert _ _ (v.certificate s)

end StackingDiagramMap

abbrev BoundarySite (C : SeparatingDiagram L) (ν μ) :=
  intervalColor (C.endpointsAt ν) (C.endpointsAt μ)

abbrev SeamSite (C : SeparatingDiagram L) :=
  C.cut.span.wholeContext .bare

abbrev CornerLabels (C : SeparatingDiagram L) :=
  (d ν : Bool) → ClosedExpression (C.endpointAction d ν)

abbrev SideOperations := (d : Bool) → Skein.SeamGrammar.SideAttachment d

namespace CornerLabels

variable (x : CornerLabels C) (u : SideOperations)

def load (C : SeparatingDiagram L) (u : SideOperations) (d ν μ : Bool) :
    BinaryExpression (BoundarySite C ν μ)
      (C.endpointAction d (inRow d ν μ)) (C.endpointAction d (outRow d ν μ)) :=
  match d with
  | false => (C.page false).leftAttachment _ _ (u false)
  | true => (C.page true).rightAttachment _ _ (u true)

abbrev toSide (d ν μ) :=
  (load C u d ν μ).right (x d _)

abbrev clasp (C : SeparatingDiagram L) (ν : Bool) :
    BinaryExpression (C.endpointAction false ν) (C.endpointAction true ν) (SeamSite C) :=
  C.cut.span.pair (C.endpointsAt ν)

def stackingDiagram : StackingDiagram where
  A := BoundarySite C
  side := C.endpointAction
  v := x
  toSide := x.toSide u
  Z := SeamSite C
  i := (clasp C false).left (x false false)
  j := (clasp C true).right (x true true)

open Skein.PhasedTangle

abbrev unaryDiagram := (x.stackingDiagram u).unaryDiagram

abbrev stackingCategories (F : GlobalDiagram .bare) :=
  (x.stackingDiagram u).stackingCategories (diagramRealization F)

def Fits (ok : C.Compatible) : Prop :=
  ∀ d ν, decoratedTangle (x d ν).wire = ok.sleeve d ν

lemma has (ok : C.Compatible) : ∃ x : CornerLabels C, x.Fits ok := by
  choose v h using fun d ν => ClosedExpression.wire_surj (C.endpointAction d ν) (basedTangle _ (ok.sleeve d ν))
  exact ⟨v, fun d ν => congrArg decoratedTangle (h d ν)⟩

lemma boundaryObject_eq (F : GlobalDiagram .bare) {ok : C.Compatible} (hx : x.Fits ok) (ν) :
    (x.stackingCategories u F).boundaryObject ν = C.linkAction ν := by
  have w d ν : (x d ν).wire = basedTangle _ (ok.sleeve d ν) :=
    congrArg (basedTangle _) (hx d ν)
  have e : (x.stackingCategories u F).boundaryObject ν =
      decoratedTangle ((clasp C ν).two.obj (x false ν).wire (x true ν).wire) := by
    cases ν
    · exact congrArg decoratedTangle ((clasp C false).left_obj ..)
    · exact congrArg decoratedTangle ((clasp C true).right_obj ..)
  rw [e, w, w]
  unfold clasp
  rw [C.cut.span.pair_two]
  exact congrArg decoratedTangle (ok.wrap ν gluingSystem_rigid)

end CornerLabels

open OAI.CategoryTheory.DG.SplitSeam in

def CornerBaseChange (E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)
    {p q : (S.splitDiagram .bare).Node}
    (x : (S.splitDiagram .bare).WestMark () p)
    (y : (S.splitDiagram .bare).EastMark () q),
    let a : (S.splitDiagram .bare).canJoin () () := trivial
    let G := (S.cutAction .bare).rename.preservesSlots.pullObj E
    TwoSidedBeckChevalley (G.act (eastAct p y)) (G.act (westAct x q))
      (G.act (westJoin x a)) (G.act (eastJoin y a))

lemma CornerLabels.valid (b : CornerBaseChange E) (x : CornerLabels C) (u : SideOperations) :
    (x.unaryDiagram u).Valid E :=
  let s := C.cut.span
  let m : (s.splitDiagram .bare).WestMark () (C.endpointsAt false) := x false false
  let n : (s.splitDiagram .bare).EastMark () (C.endpointsAt true) := x true true
  ((s.cutAction .bare).corners E m n trivial m rfl n rfl (u false) (u true) (b s m n)).fst

structure GeometricComparison (c : DiagramEmbedding C C') : Prop where
  src : C.Compatible
  tgt : C'.Compatible
  ok : c.Compatible

namespace GeometricComparison

variable {c : DiagramEmbedding C C'} (g : GeometricComparison c)

abbrev route (ν) := g.ok.route g.src g.tgt ν

abbrev track (ν μ) : UnaryEmbedding (BoundarySite C ν μ) (BoundarySite C' ν μ) :=
  cylinderRoute (g.route ν) (g.route μ)

abbrev shift (d ν) : UnaryEmbedding (C.endpointAction d ν) (C'.endpointAction d ν) :=
  (g.ok.pageMap d).route d (g.route ν)

abbrev run : UnaryEmbedding (SeamSite C) (SeamSite C') :=
  g.ok.collarMap.route _

def move (x : CornerLabels C) : CornerLabels C' :=
  fun d ν => (g.shift d ν).sendClosedExpression (x d ν)

open Skein.PhasedTangle

private lemma move_act {a b : BoundaryColor .bare} (p : UnaryEmbedding a b)
    (z : ClosedExpression a) :
    decoratedTangle (p.sendClosedExpression z).wire = p.compatibleEmbeddings.op.insert
      (fun _ => decoratedTangle z.wire) := by
  rw [p.sendClosedExpression_wire, ←unaryOp_eq]
  rfl

lemma fits {x : CornerLabels C} (h : x.Fits g.src) : (g.move x).Fits g.tgt := by
  intro d ν
  unfold move
  rw [move_act]
  refine Eq.trans (congrArg (fun z => (g.shift d ν).compatibleEmbeddings.op.insert (fun _ => z))
      (h d ν)) ?_
  exact g.ok.glide g.src g.tgt d ν

open CornerLabels in
lemma shear (u : SideOperations) (d ν μ) :
    IsIntertwiner (load C u d ν μ) (load C' u d ν μ)
      (g.track ν μ) (g.shift d _) (g.shift d _) := by
  cases d
  · exact (g.ok.pageMap false).shearWest (g.route ν) (g.route μ) _
  · exact (g.ok.pageMap true).shearEast (g.route ν) (g.route μ) _

lemma clasp (ν) :
    IsIntertwiner (CornerLabels.clasp C ν) (CornerLabels.clasp C' ν)
      (g.shift false ν) (g.shift true ν) g.run :=
  g.ok.collarMap.shearPair (g.route ν)

variable (x : CornerLabels C) (u : SideOperations)

def stackingDiagramMap :
    StackingDiagramMap (x.stackingDiagram u) ((g.move x).stackingDiagram u) where
  act ν μ := (g.track ν μ).unaryExpression
  shift d ν := (g.shift d ν).unaryExpression
  stackHom := g.run.unaryExpression

abbrev diagramMap := (g.stackingDiagramMap x u).diagramMap

private lemma move_pos {a b : BoundaryColor .bare} (p : UnaryEmbedding a b)
    (z : ClosedExpression a) :
    (E.map p.unaryExpression.erased).obj (printedObject E z) = printedObject E
      (p.sendClosedExpression z) := by
  rw [← p.liftToClasses_unaryExpression]
  exact (p.nullaryValue_sendClosedExpression z E).symm

lemma valid (b : CornerBaseChange E) :
    (g.diagramMap x u).Valid E where
  src := x.valid b u
  tgt := (g.move x).valid b u
  s := ((g.shear u true false true).right (x true true)).map E
  t := ((g.shear u false false true).right (x false false)).map E
  i := ((g.clasp false).left (x false false)).map E
  j := ((g.clasp true).right (x true true)).map E
  x := move_pos (g.shift true false) (x true false)
  y := move_pos (g.shift false true) (x false true)

abbrev realizedStackingMap (F : GlobalDiagram .bare) := (g.stackingDiagramMap x u).realizedStackingMap (diagramRealization F)

lemma preservesCalibration [BarBaseChange] (s : ComparisonSpan F E) (b : CornerBaseChange E) :
    PreservesCalibration (g.realizedStackingMap x u F).squareMap :=
  (g.stackingDiagramMap x u).preservesCalibration s (g.valid x u b)

lemma bent (s : ComparisonSpan F E) : (g.realizedStackingMap x u F).Bent :=
  fun d ν => (slash_naturallyIso s ((g.shear u d ν ν).right (x d _))).symm

end GeometricComparison

open Skein.PhasedTangle

lemma GeometricComparison.stackHom_uno {c : DiagramEmbedding C C'} (g : GeometricComparison c) :
    g.run.unaryExpression.uno = emptyInsertions.one .bare C.ambient.withoutBoundary
      C'.ambient.withoutBoundary c.embed := by
  have e : g.run.unaryExpression.uno.obj emptyTangle = emptyTangle := by
    apply (basedTangleEquiv _).injective
    change (Skein.PhasedTangle.phasedUnary g.run.unaryExpression.uno).insert
      (fun _ => decoratedTangle emptyTangle) = _
    rw [unaryOp_eq]
    apply act_eq
    exact (g.run.carries (fun _ => Function.surjective_id) (decoratedTangle emptyTangle)).unique
      ⟨rfl, fun _ _ => rfl⟩
  refine phasedUnary_span ?_ emptyTangle (e.trans (emptyInsertions.unary_empty ..).symm)
  rw [g.run.unaryExpression_uno_e]
  exact congrArg Manifold.Collars.OrientedEmbedding.f (emptyInsertions.unary_supported ..).1.symm

variable {S : PhasePair} (R : S.Reflection)

lemma barComparison_unary_iff_push {h : PhaseMode} {a b : PhasedSite h} (p : UnaryOp a b)
    (w : Bool → PhasedTangle a) :
    BarComparison ((R.diskAction.one p).mapCohomology (i := w false) (i' := w true)) ↔
    BarComparison ((strict (push (S.globalDiagram h) (Skein.PhasedTangle.phasedUnary p))).map
      (i:=decoratedTangle (w false)) (j:=decoratedTangle (w true))) := by
  have sq : NaturallyIso
      (strict (Skein.SpatialAlgebra.phasedUnary (S.globalDiagram h) p) ≫ strict (enterPhasedFiber _ _))
      (strict (enterPhasedFiber _ a) ≫ strict (push (S.globalDiagram h) (Skein.PhasedTangle.phasedUnary p))) := by
    rw [← strict_comp, ← strict_comp, phasedUnary_enter]
    exact .refl _
  exact sq.barComparison_square
    (qff_of_iso (Q.map (enterPhasedFiber (S.globalDiagram h) a)))
    (qff_of_iso (Q.map (enterPhasedFiber (S.globalDiagram h) b)))
    (x := w false) (y := w true) ⟨CategoryTheory.BigradedDG.Morita.CohomologyIso.refl ..⟩ ⟨CategoryTheory.BigradedDG.Morita.CohomologyIso.refl ..⟩

lemma GeometricComparison.barComparison {c : DiagramEmbedding C C'} (g : GeometricComparison c)
    (x : CornerLabels C) (hx : x.Fits g.src) (u : SideOperations)
    (w : Bool → PhasedTangle (closedSite .bare C.ambient)) (e : ∀ ν, (w ν).tangle.w = (C.links ν).w)
    (t : let F := S.globalDiagram .bare
         let z := (x.stackingCategories u F).boundaryObject
         BarComparison ((g.realizedStackingMap x u F).stackHom.map (i := z false) (j := z true))) :
    BarComparison ((R.diskAction.unaryPlacementAction .bare C.ambient.withoutBoundary C'.ambient.withoutBoundary
          c.embed).mapCohomology (i := w false) (i' := w true)) := by
  have ea (ν : Bool) :
      decoratedTangle (w ν) = (x.stackingCategories u (S.globalDiagram .bare)).boundaryObject ν :=
    (act_eq (y := C.linkAction ν) (e ν)).trans (x.boundaryObject_eq u (S.globalDiagram .bare) hx ν).symm
  apply (barComparison_unary_iff_push R (emptyInsertions.one .bare C.ambient.withoutBoundary
        C'.ambient.withoutBoundary c.embed) w).mpr
  rw [ea, ea, ←g.stackHom_uno]
  exact t

end Geometry.ExoticSphere.Annulus.ParallelCores.PlanarLines

end

end OAI
