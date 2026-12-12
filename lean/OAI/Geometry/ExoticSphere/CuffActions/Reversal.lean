import OAI.Geometry.ExoticSphere.CuffActions.EasternComparison
import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.Collar.EquivariantComparison

/-!
Slot conditions lift reversal to the actions used in the eastern estimate.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG
open Skein.CouponArray

private lemma map_nib {Y : Manifold.Collars.OrientedManifold 2} {h} {s : Seam}
    (A : Skein.SeamGrammar.Labeling h Y s) (p : s.Node) (d : Skein.SeamGrammar.VerticalStack.Pair) :
    A.intervalColorRename.functor.map (PairedActions.compositionOp p).underlying =
      termArrow (stackPlacement (A.label p) (A.label p) (A.label p) d).erase := by
  refine Eq.trans ?_ (A.map_stack p p p d)
  apply congrArg A.intervalColorRename.functor.map
  apply WordGrammar.hom_ext
  intro i
  obtain rfl : i = 0 := Fin.eq_zero i
  funext _
  rfl

variable {B : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}

section actor

variable {Y : Manifold.Collars.OrientedManifold 2} (p : SurfacePoints .bare Y)

private abbrev spot : (incidenceDiagram .bare Y).Node := p

private abbrev reindexAction (Y : Manifold.Collars.OrientedManifold 2) :=
  (incidenceDiagramMarkingAssignment .bare Y).intervalColorRename

private lemma pin_eq (x : ClosedExpression (intervalColor p p)) :
    mapNullary (reindexAction Y) (PairedActions.nullaryOperation (p := spot p) (.mark x)) =
      markOfWire x :=
  ActiveCat.Hom.ext ((incidenceDiagramMarkingAssignment .bare Y).map_pin (p := spot p) (.mark x))

private lemma unit_eq (u : NullaryOperation (atom (intervalColor p p)))
    (e : u.underlying = termArrow (unitPlacement p).erase) :
    mapNullary (reindexAction Y) (PairedActions.nullaryOperation (.unit (spot p))) = u :=
  ActiveCat.Hom.ext (((incidenceDiagramMarkingAssignment .bare Y).map_pin (.unit (spot p))).trans
      e.symm)

private lemma nib_eq (m : ProductOperation (atom (intervalColor p p)))
    (e : m.underlying = termArrow (stackPlacement p p p halfStrips).erase) :
    mapProduct (reindexAction Y) (PairedActions.compositionOp (spot p)) = m :=
  ActiveCat.Hom.ext ((map_nib (incidenceDiagramMarkingAssignment .bare Y) (spot p) halfStrips).trans
      e.symm)

end actor

variable [Skein.CylinderMovie.HasMovieOperations] [Skein.CylinderReparam.IntervalOperations]
  {K : Skein.BallOperations} {t : MovieEvaluation K B}

lemma bend (tr : t.HasDuals) {Y : Manifold.Collars.OrientedManifold 2} (p : SurfacePoints .bare Y)
    (u : NullaryOperation (atom (intervalColor p p)))
    (m : ProductOperation (atom (intervalColor p p)))
    (eu : u.underlying = termArrow (unitPlacement p).erase)
    (em : m.underlying = termArrow (stackPlacement p p p halfStrips).erase)
    (x z : ClosedExpression (intervalColor p p))
    (h : z.wire = Skein.Cylinder.labelOperations.bar x.wire) :
    AdjointPair B u m (markOfWire x) (markOfWire z) := by
  obtain ⟨d, price⟩ := tr.adj_zero x z h
  have k := (bendNullaryOperation_rename (reindexAction Y) _ _ _ B _).mpr
    (PairedActions.extract (p := spot p) (.mark x) (.mark z) _ d price)
  rw [pin_eq, pin_eq, unit_eq p u eu, nib_eq p m em] at k
  exact k

private abbrev bareEmptyLabel : SurfacePoints .bare threeAnnuli := 0

private abbrev CuffKeys := BoundaryData .bare (bandRegion threeAnnuli)

private abbrev sheet (a : CuffKeys) : BoundaryColor .bare := ⟨_, a⟩

private lemma bow (tr : t.HasDuals)
    (a : CuffKeys) (keys : a = intervalLabels bareEmptyLabel bareEmptyLabel)
    (u : NullaryOperation (atom (CuffActions.sheet a)))
    (m : ProductOperation (atom (CuffActions.sheet a)))
    (v : Placement ctx⟦⟧.color (CuffActions.sheet a))
    (f : PairTap (CuffActions.sheet a) (CuffActions.sheet a) (CuffActions.sheet a))
    (b : ∀ i, i ∈ f.used)
    (ev : u.underlying = termArrow v.erase)
    (ef : m.underlying = termArrow f.erase)
    (el : (f.leg (b 0)).ambient.f = Prod.map id halfStrips.lowerProfile.bandMap)
    (er : (f.leg (b 1)).ambient.f = Prod.map id halfStrips.upperProfile.bandMap)
    (e : (CuffActions.sheet a).site = cuffBoundary .bare)
    (y : PhasedTangle (cuffBoundary .bare)) :
    ∃ x z : ClosedExpression (CuffActions.sheet a),
      (e ▸ x.wire) = y ∧
      (e ▸ z.wire : PhasedTangle (cuffBoundary .bare)) = dualLabel (Y := threeAnnuli)
        Skein.Cylinder.labelOperations y ∧
      AdjointPair B u m (markOfWire x) (markOfWire z) := by
  subst a
  have hv : unitPlacement bareEmptyLabel = v :=
    Placement.vac_eq _ _ (by ext i; exact Fin.elim0 i)
  have hf : f = stackPlacement bareEmptyLabel bareEmptyLabel bareEmptyLabel halfStrips :=
    eq_stackPlacement halfStrips el er
  rw [← hv] at ev
  rw [hf] at ef
  obtain ⟨x, hx⟩ := ClosedExpression.wire_surj (intervalColor bareEmptyLabel bareEmptyLabel) y
  obtain ⟨z, hz⟩ :=
    ClosedExpression.wire_surj (intervalColor bareEmptyLabel bareEmptyLabel)
      (dualLabel (Y := threeAnnuli) Skein.Cylinder.labelOperations x.wire)
  exact ⟨x, z, hx, hz.trans (congrArg _ hx), bend tr bareEmptyLabel u m ev ef x z hz⟩

variable {n : ℕ} (T : ThreeEnds n) {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage)

lemma liftsReversal (tr : t.HasDuals) : LiftsReversal T S B := by
  have ext (a b : CuffKeys) (g : a.ends = b.ends) (h : a.sideLabels = b.sideLabels) : a = b := by
    cases a; cases b; cases g; cases h; rfl
  have h : (bareCuffContext T S).boundaryData = intervalLabels bareEmptyLabel bareEmptyLabel :=
    ext _ _ rfl (funext <| by rintro (_|_) <;> rfl)
  exact ⟨Skein.Cylinder.labelOperations, bow tr (bareCuffContext T S).boundaryData h
    (seamUnit (bareDiagram T S) emptyCuffLabel) (compositionOp (bareDiagram T S) emptyCuffLabel)
    (bareUnitMap T S) (bareStack T S halfStrips) (bareStack_mem T S halfStrips)
    (white_mark T S) (bareStack_mark T S halfStrips)
    (bareStack_l ..) (bareStack_r ..) rfl⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (T : ThreeEnds n)
  (e : HullComparison D F P)
  (Z : LiftedAction (D .lifted)) (V : LiftedAction (D .bare))
  {U : BoundaryPiece threeAnnuli}
  (S : Cutting U T.eastPage)

include V

open _root_.CategoryTheory in
theorem fitsPageGenerators_of_actionLifts {u : D .lifted ⟶ onPullback (forget .lifted) (D .bare)}
    (p : CuffModel F P l k L) (dim : e.Dim u)
    (broad : OperadicCorrespondence.PreservesCuts (D .bare))
    (d : ActionLifts T S) (f : LiftsReversal T S (D .bare)) :
    FitsPageGenerators T e Z S := by
  obtain ⟨c, C⟩ := phaseComparison T e Z V S p dim broad
  exact eastFit (bareRealization T e V S p.full d f) p C

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

open _root_.CategoryTheory in
lemma LiftsReversal.map {n : ℕ} {T : ThreeEnds n} {U : BoundaryPiece threeAnnuli}
    {S : Cutting U T.eastPage}
    {B B' : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
    (f : LiftsReversal T S B) (h : B ⟶ B') : LiftsReversal T S B' := by
  obtain ⟨r, w⟩ := f
  refine ⟨r, fun y => ?_⟩
  obtain ⟨x, z, hx, hz, g⟩ := w y
  exact ⟨x, z, hx, hz, g.map h⟩

variable {n : ℕ} {d : Skein.SpatialAlgebra.PhasePair} {R : d.Reflection}
    {H : Morita.PerfectHulls} {b : CylinderOps}
    {F : Skein.TangleOperad.PerfectAction H R.diskAction} {P : F.action.OperadLaws}
    {k : AnnularModelAt R.diskAction b models .bare} {l : AnnularModelAt R.diskAction b
        models .lifted}
    {L : PageSummands H R.diskAction n}

lemma fitsPageGenerators [Skein.CylinderMovie.HasMovieOperations]
    [Skein.CylinderReparam.IntervalOperations]
    (T : ThreeEnds n) (M : EquivariantModel R)
    (fit : F.Comparison P) (clear : F.ExtendsPhaseErasure R.forgetfulTransport)
    (Z : LiftedAction (M.completedDiagram .lifted)) (V : LiftedAction (M.completedDiagram .bare))
    (p : CuffModel F P l k L) (broad : OperadicCorrespondence.PreservesCuts
        (M.completedDiagram .bare))
    {K : Skein.BallOperations} {t : MovieEvaluation K (M.classDiagram .bare)} (tr : t.HasDuals)
    {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage) :
    FitsPageGenerators T (M.hullComparison fit) Z S :=
  fitsPageGenerators_of_actionLifts T _ Z V S p (M.hullComparison_dim fit clear) broad
    (actionLifts T S) ((liftsReversal T S tr).map (M.completion .bare))

end CuffActions

end

end OAI.Geometry.ExoticSphere
