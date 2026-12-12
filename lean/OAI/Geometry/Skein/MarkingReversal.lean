import OAI.Geometry.Skein.Collar.MarkedStacking
import OAI.Geometry.Skein.Collar.ReflectionAction
import OAI.Geometry.Skein.SurfaceRepresentatives

/-!
The marking diagram intertwines a cylinder action and its opposite.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory
open OAI.CategoryTheory.DG.PathColor hiding Diagram
open OAI.CategoryTheory.DG.SubstitutionSystem

variable {V : Type}

private lemma strike {C : Type*} [Category* C] (F : TermContext (PathColor V) ⥤ C)
    {n : ℕ} {x x' : Fin n → PathColor V} {y y' : Fin 1 → PathColor V}
    (f : TermContext.mk n x ⟶ TermContext.mk 1 y) (g : TermContext.mk n x' ⟶ TermContext.mk 1 y')
    (hx : ∀ i, x i = x' i) (hy : ∀ i, y i = y' i)
    (h : InputOrder.order (f.term (0 : Fin 1)) = InputOrder.order (g.term (0 : Fin 1))) :
    HEq (F.map f) (F.map g) := by
  cases funext hx; cases funext hy
  suffices f = g by rw [this]
  apply TermContext.hom_ext
  intro i
  change Fin 1 at i
  obtain rfl := Subsingleton.elim i 0
  exact order_injective h

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p : V → SurfacePoints h Y)
  (s : OAI.CategoryTheory.DG.PathColor.SingleEdge V)

theorem markingDiagram_seed :
    (markingDiagram p).map s.pointedCospan.pointMap =
      termArrow (x := ctx⟦⟧) (c := intervalColor (p s.tgt) (p s.tgt))
        (unitClosedExpression (p s.tgt)).erase := by
  refine Eq.trans ?_ ((markingOnly p).map_nullaryRealizable s.tgt)
  refine eq_of_heq (strike (n := 0) (markingOnly p).intervalColorRename.functor
    s.pointedCospan.pointMap.hom _ (fun i => Fin.elim0 i) (fun i => by fin_cases i; rfl) ?_)
  exact s.unit_order _

theorem markingDiagram_stack (P : VerticalStack.Pair) :
    (markingDiagram p).map s.pointedCospan.arrow =
      termArrow (x := ctx⟦intervalColor (p s.tgt) (p s.src), intervalColor (p s.src) (p s.tgt)⟧)
        (c := intervalColor (p s.tgt) (p s.tgt))
        (stackUnaryExpression (p s.tgt) (p s.src) (p s.tgt) P).expression.erase := by
  refine Eq.trans ?_ ((markingOnly p).map_stack s.tgt s.src s.tgt P)
  refine eq_of_heq (strike (n := 2) (markingOnly p).intervalColorRename.functor
    s.pointedCospan.arrow.hom _ (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i; rfl) ?_)
  exact s.pointedCospan_order _

theorem markingDiagram_toPlus :
    (markingDiagram p).map (toPlus s.vertexString) =
      (ContextPartition.first (intervalColor (p s.tgt) (p s.src)) ctx⟦intervalColor (p s.src) (p s.tgt)⟧).snd := by
  refine (eq_of_heq (strike (n := 2) (markingOnly p).intervalColorRename.functor
    (toPlus s.vertexString).hom
    (termArrow (var ctx⟦of s.tgt s.src, of s.src s.tgt⟧ (1 : Fin 2)))
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i; rfl)
    (toPlus_order _ _))).trans ?_
  erw [SubstitutionMap.map_termArrow, (markingOnly p).intervalColorRename.normalizedTerm_var
    ctx⟦of s.tgt s.src, of s.src s.tgt⟧ (1 : Fin 2)]
  apply TermContext.hom_ext
  intro i; change Fin 1 at i; fin_cases i
  rfl

theorem markingDiagram_toMinus :
    (markingDiagram p).map (toMinus s.vertexString) =
      (ContextPartition.first (intervalColor (p s.tgt) (p s.src)) ctx⟦intervalColor (p s.src) (p s.tgt)⟧).fst := by
  refine (eq_of_heq (strike (n := 2) (markingOnly p).intervalColorRename.functor
    (toMinus s.vertexString).hom
    (termArrow (var ctx⟦of s.tgt s.src, of s.src s.tgt⟧ (0 : Fin 2)))
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i; rfl)
    (toMinus_order _ _))).trans ?_
  erw [SubstitutionMap.map_termArrow, (markingOnly p).intervalColorRename.normalizedTerm_var
    ctx⟦of s.tgt s.src, of s.src s.tgt⟧ (0 : Fin 2)]
  apply TermContext.hom_ext
  intro i; change Fin 1 at i; fin_cases i
  rfl

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG EnhancedSewing Collar SeamAction CylinderReparam
open _root_.CategoryTheory
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Reflection E)

private lemma split_opp {J : Type*} [Category* J] [HasProjections J]
    (X : SplitDiagram J DGCat) {x y z : J}
    {f f' : x ⟶ y} {g g' : x ⟶ z}
    (c : Cuts f g) (d : Cuts g' f') (l : g = g') (r : f = f')
    {u : (X.obj x).Obj} {a : (X.obj y).Obj} {b : (X.obj z).Obj}
    (e : (X.split d).obj u = (b, a)) :
    (X.split c).obj u = (a, b) := by
  cases l; cases r
  exact (DGCat.obj_congr (X.flip d) u).trans (congrArg Prod.swap e)

variable (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y))
variable (x : MarkedObject E (intervalColor s.tgt s.src))
  (y : MarkedObject E (intervalColor s.src s.tgt))

lemma unpair_both :
    (((unpair _).realize (actionDiagram id E)).app s.vertexString).obj (x.both y) =
      (y.label, x.label) :=
  split_opp E ((markingDiagram_tight id).cuts (double_cuts s.vertexString)) (ContextPartition.first _ _).cuts
    (markingDiagram_toMinus id s) (markingDiagram_toPlus id s) (x.peel_both y)

private lemma castHom {J : Type*} [Category* J] [HasProjections J] (X : SplitDiagram J DGCat)
    {x y : J} {f g : x ⟶ y} {a : Active f} {b : Active g} (e : f = g) :
    X.map a = X.map b := by cases e; rfl

abbrev inducedPair (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y)) :=
  s.pointedTarget (actionDiagram id E)

lemma inducedPair_basepoint (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    (inducedPair E s).basepoint = (MarkedObject.identityObject E s.tgt).label :=
  congrArg (E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0)))) (markingDiagram_seed id s)

lemma stack_join (g : OrderedPair) :
    (inducedPair E s).arrow.obj (x.both y) = (x.join y g).label :=
  DGCat.obj_congr (castHom E
    (a := (markingDiagram_tight id).active s.pointedCospan.active)
    (b := BinaryExpression.erased (stackUnaryExpression s.tgt s.src s.tgt (forkStrips g)))
    (markingDiagram_stack id s (forkStrips g))) (x.both y)

lemma opComparison_vertexString :
    (OAI.CategoryTheory.DG.PathColor.opComparison (actionDiagramNegative id t)).app s.vertexString =
      t.reflectionEquiv (cylinderFlip s.tgt s.src) :=
  congrArg (fun f => DGCat.rotate (DGCat.opp.map f ≫ t.hom.app ctx⟦intervalColor s.src s.tgt⟧))
    (castHom E (a := reverseMap_active id ((plus _).obj s.vertexString))
      (b := (cylinderFlip s.tgt s.src).classArrow.active_singletonMap)
      (reverseMap_one id ((plus _).obj s.vertexString).obj.color))

variable (e : y.closedExpression = cylinderReverse _ _ x.closedExpression)
include e

lemma pairing_both :
    ((OAI.CategoryTheory.DG.PathColor.opComparison (actionDiagramNegative id t)).app s.vertexString).obj x.label = y.label := by
  erw [opComparison_vertexString, ← x.label_eq, ← y.label_eq]
  exact t.reflectionEquiv_closedExpression _ _ _ (by rw [e, cylinderReverse_switched])

lemma comparisonDiagram_both :
    ((((comparisonDiagram t).pairedAction Y).pair).app s.vertexString).obj (x.both y) =
    (y.label, y.label) := by
  refine (congrArg (Prod.map id ((OAI.CategoryTheory.DG.PathColor.opComparison (actionDiagramNegative id t)).app
          s.vertexString).obj)
    (unpair_both s x y)).trans ?_
  exact Prod.ext rfl (pairing_both t s x y e)

end

end OAI.Geometry.Skein.PairingDescent
