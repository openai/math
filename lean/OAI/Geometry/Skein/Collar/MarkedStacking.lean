import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.Collar.PartialSubstitution
import OAI.Geometry.Skein.Collar.UnitAndStack
import OAI.Geometry.Skein.CupCap.NestedProfiles
import OAI.Geometry.Skein.SeamClosure

/-!
Stacking on marked collars agrees with the single-seam action and satisfies the unit and
associativity laws.
-/

open OAI.CategoryTheory.DG.Seam (NullaryArrow)

namespace OAI.Geometry.Skein.SeamGrammar.Labeling

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open Collar OAI.CategoryTheory.DG CouponArray EnhancedSewing

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

universe u
variable {s : OAI.CategoryTheory.DG.Seam.{u}} (A : Labeling h Y s)
variable {p q r : s.Node}

private theorem eq_of_singleton_word_eq {x : TermContext s.ArrowColor} {c : s.ArrowColor}
    {f g : x ⟶ ctx⟦c⟧} (h : (f.term 0).word () = (g.term 0).word ()) : f = g := by
  apply WordGrammar.hom_ext
  intro i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  funext _
  exact h

def markedTermPin :
    NullaryArrow p q → SubstitutionSystem.Term ctx⟦⟧ (intervalColor (A.label p) (A.label q))
  | .unit _ => (unitClosedExpression _).erase
  | .mark m => A.markedTerm m

theorem map_pin (a : NullaryArrow p q) :
    A.intervalColorRename.functor.map (s.arrowColorComposition.generator a).underlying =
      termArrow (A.markedTermPin a) := by
  cases a with
  | unit =>
    refine Eq.trans ?_ (A.map_nullaryRealizable _)
    exact congrArg A.intervalColorRename.functor.map (eq_of_singleton_word_eq rfl)
  | mark a =>
    refine Eq.trans ?_ (A.map_key ⟨p, q, a⟩)
    exact congrArg A.intervalColorRename.functor.map (eq_of_singleton_word_eq rfl)

private abbrev base (a : NullaryArrow p q) :
    SubstitutionSystem.Term ctx⟦⟧ (VerticalStack.cell p q) :=
  (s.arrowColorComposition.generator a).underlying.term (0 : Fin 1)

private theorem interpret_base (a : NullaryArrow p q) :
    A.intervalColorRename.normalizedTerm (base a) = A.markedTermPin a :=
  (A.intervalColorRename.map_component (s.arrowColorComposition.generator a).underlying
      (0 : Fin 1)).symm.trans
    (congrArg (fun f => f.term (0 : Fin 1)) (A.map_pin a))

private abbrev stack (p q r : s.Node) :=
  termArrow (x := VerticalStack.pair p q r) (c := VerticalStack.cell p r)
    (VerticalStack.stack p q r)

private theorem factor_left (a : NullaryArrow p q) (r : s.Node) :
    (s.arrowColorComposition.left a r).underlying =
    prependConstant (base a) (VerticalStack.cell q r) ≫ stack p q r := by
  cases a <;> exact eq_of_singleton_word_eq rfl

private theorem factor_right (a : NullaryArrow p q) (r : s.Node) :
    (s.arrowColorComposition.right a r).underlying =
    appendConstant (VerticalStack.cell r p) (base a) ≫ stack r p q := by
  cases a <;> exact eq_of_singleton_word_eq rfl

private theorem duo_eq (a : NullaryArrow p q) (b : NullaryArrow q r) :
    (s.arrowColorComposition.composite a b).underlying =
      (s.arrowColorComposition.generator b).underlying ≫
      (s.arrowColorComposition.left a r).underlying := by
  cases a <;> cases b <;> exact eq_of_singleton_word_eq rfl

abbrev labeledInterval (p q : s.Node) := intervalColor (A.label p) (A.label q)

abbrev stackingOp (p q r : s.Node) (P : VerticalStack.Pair) :=
  stackUnaryExpression (A.label p) (A.label q) (A.label r) P

theorem map_left (a : NullaryArrow p q) (r : s.Node)
    {x : ClosedExpression (A.labeledInterval p q)} (hx : x.erase = A.markedTermPin a)
      (P : VerticalStack.Pair) :
    A.intervalColorRename.functor.map (s.arrowColorComposition.left a r).underlying =
    termArrow (x := ctx⟦A.labeledInterval q r⟧) (c := A.labeledInterval p r)
      ((A.stackingOp p q r P).left x).expression.erase := by
  rw [factor_left, Functor.map_comp, SubstitutionMap.map_prependConstant, interpret_base, ←hx,
    BinaryExpression.erased_left]
  exact congrArg (_ ≫ ·) (A.map_stack _ _ _ P)

theorem map_right (a : NullaryArrow p q) (r : s.Node)
    {x : ClosedExpression (A.labeledInterval p q)} (hx : x.erase = A.markedTermPin a)
      (P : VerticalStack.Pair) :
    A.intervalColorRename.functor.map (s.arrowColorComposition.right a r).underlying =
    termArrow (x := ctx⟦A.labeledInterval r p⟧) (c := A.labeledInterval r q)
      ((A.stackingOp r p q P).right x).expression.erase := by
  rw [factor_right, Functor.map_comp, SubstitutionMap.map_appendConstant, interpret_base, ←hx,
    BinaryExpression.erased_right]
  exact congrArg (_ ≫ ·) (A.map_stack _ _ _ P)

theorem map_duo (a : NullaryArrow p q) (b : NullaryArrow q r)
    {x : ClosedExpression (A.labeledInterval p q)} {y : ClosedExpression (A.labeledInterval q r)}
    (hx : x.erase = A.markedTermPin a) (hy : y.erase = A.markedTermPin b)
    (P : VerticalStack.Pair) :
    A.intervalColorRename.functor.map (s.arrowColorComposition.composite a b).underlying =
    termArrow (x := ctx⟦⟧) (c := A.labeledInterval p r)
      ((A.stackingOp p q r P).act x y).erase := by
  rw [duo_eq, Functor.map_comp, map_pin, A.map_left _ _ hx P,
    ←hy, ←BinaryExpression.left_act, ←erase_geometricArrow, ←erase_geometricArrow,
    ←Functor.map_comp, ←UnaryExpression.geometricArrow_act, erase_geometricArrow]

abbrev intervalAlgebra (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  (A.intervalColorRename.preservesSlots.pullObj E).actionOfGenerators

private theorem point {c : BoundaryColor h} (x : MarkedObject E c)
    (f : ctx⟦⟧ ⟶ ctx⟦c⟧) (e : f = termArrow x.closedExpression.erase) :
    E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) f = x.label := by
  subst f
  exact x.label_eq

theorem pin (a : NullaryArrow p q) (x : MarkedObject E (A.labeledInterval p q))
    (hx : x.closedExpression.erase = A.markedTermPin a) :
    (A.intervalAlgebra E).generator a = x.label :=
  Labeling.point x _ ((A.map_pin a).trans (congrArg termArrow hx.symm))

theorem composite_eq_join_label (a : NullaryArrow p q) (b : NullaryArrow q r)
    (x : MarkedObject E (A.labeledInterval p q)) (y : MarkedObject E (A.labeledInterval q r))
    (hx : x.closedExpression.erase = A.markedTermPin a) (hy : y.closedExpression.erase =
        A.markedTermPin b)
    (P : VerticalStack.Pair) :
    (A.intervalAlgebra E).composite a b = (x.two (A.stackingOp p q r P) y).label :=
  Labeling.point _ _ (A.map_duo a b hx hy P)

variable (E)

private theorem unary {c d : BoundaryColor h}
    (t : UnaryExpression c d) (f : ctx⟦c⟧ ⟶ ctx⟦d⟧)
    (e : f = termArrow t.expression.erase) (hf : Active f) :
    E.map hf = E.map t.erased := by subst f; rfl

theorem left (a : NullaryArrow p q) (r : s.Node)
    {x : ClosedExpression (A.labeledInterval p q)} (hx : x.erase = A.markedTermPin a)
      (P : VerticalStack.Pair) :
    (A.intervalAlgebra E).left a r = E.map ((A.stackingOp p q r P).left x).erased :=
  unary E _ _ (A.map_left a r hx P)
    (A.intervalColorRename.preservesSlots.active (s.arrowColorComposition.left a r).active)

theorem right (a : NullaryArrow p q) (r : s.Node)
    {x : ClosedExpression (A.labeledInterval p q)} (hx : x.erase = A.markedTermPin a)
      (P : VerticalStack.Pair) :
    (A.intervalAlgebra E).right a r = E.map ((A.stackingOp r p q P).right x).erased :=
  unary E _ _ (A.map_right a r hx P)
    (A.intervalColorRename.preservesSlots.active (s.arrowColorComposition.right a r).active)

end

end OAI.Geometry.Skein.SeamGrammar.Labeling

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

abbrev markedAction (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (Y : Manifold.Collars.OrientedManifold 2) :=
  (incidenceDiagramMarkingAssignment h Y).intervalAlgebra E

namespace MarkedObject

abbrev mark (x : MarkedObject E (intervalColor p q)) :
    NullaryArrow (s := incidenceDiagram h Y) p q :=
  .mark x.closedExpression

def identityObject (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (p : SurfacePoints h Y) :
    MarkedObject E (intervalColor p p) :=
  ((unitClosedExpression p).markedObject E).rewire (labelOperations.straight p)
    (unitClosedExpression_wire p)

def join (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
    (g : OrderedPair) :
    MarkedObject E (intervalColor p r) :=
  x.two (stackUnaryExpression _ _ _ (forkStrips g)) y

abbrev configuration (x : MarkedObject E (intervalColor p q)) :
    DecoratedTangle (Cylinder.label p q).signature := toLabel (decoratedTangle x.wire)

theorem reflectionFunctor_bar (w : EnhancedSewing.PhasedTangle (labelOperations.atQ p q)) :
    toLabel (decoratedTangle (labelOperations.bar w)) = (toLabel (decoratedTangle w)).mirror := by
  change toLabel (decoratedTangleBack _ ((phasedUnary (labelOperations.backtrack p q)).insert
        (fun _ => decoratedTangle w))) = _
  rw [labelOperations_backtrack]
  rfl

theorem reflectionFunctor_involutive (w : EnhancedSewing.PhasedTangle (labelOperations.atQ p q)) :
    labelOperations.bar (labelOperations.bar w) = w := by
  have e :
      toLabel (decoratedTangle (labelOperations.bar (labelOperations.bar w))) =
        toLabel (decoratedTangle w) := by
    rw [reflectionFunctor_bar, reflectionFunctor_bar]
    exact mirror_mirror _
  exact congrArg (fun a => basedTangle _ (ofLabel a)) e

theorem configuration_bar {x : MarkedObject E (intervalColor p q)}
    {y : MarkedObject E (intervalColor q p)}
    (e : y.wire = labelOperations.bar x.wire) :
    y.configuration = x.configuration.mirror := by
  rw [configuration, e]
  exact reflectionFunctor_bar _

theorem join_configuration [IntervalOperations]
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
      (g : OrderedPair) :
    (x.join y g).configuration = concat x.configuration y.configuration rfl g := by
  change toLabel ((twoAt (composableLabels p q r) (stackUnaryExpression p q r _).two).insert
    (fun i => (orderedStackPair x.configuration y.configuration i).retag (composableLabels_signature p q r i))) = _
  rw [stackUnaryExpression_twoAt, concat_orderedStack]
  rfl

theorem identityObject_pin (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (p : SurfacePoints h Y) :
    (markedAction E Y).generator (.unit p) = (identityObject E p).label :=
  (incidenceDiagramMarkingAssignment h Y).pin _ _ rfl

theorem pin (x : MarkedObject E (intervalColor p q)) :
    (markedAction E Y).generator x.mark = x.label :=
  (incidenceDiagramMarkingAssignment h Y).pin _ _ rfl

theorem composite_eq_join_label (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
    (g : OrderedPair) :
    (markedAction E Y).composite x.mark y.mark = (x.join y g).label :=
  (incidenceDiagramMarkingAssignment h Y).composite_eq_join_label _ _ x y rfl rfl _

theorem left (x : MarkedObject E (intervalColor p q)) (r : SurfacePoints h Y) (g : OrderedPair) :
    (markedAction E Y).left x.mark r =
      E.map ((stackUnaryExpression p q r (forkStrips g)).left x.closedExpression).erased :=
  (incidenceDiagramMarkingAssignment h Y).left E _ _ rfl _

theorem right (x : MarkedObject E (intervalColor p q)) (r : SurfacePoints h Y) (g : OrderedPair) :
    (markedAction E Y).right x.mark r =
      E.map ((stackUnaryExpression r p q (forkStrips g)).right x.closedExpression).erased :=
  (incidenceDiagramMarkingAssignment h Y).right E _ _ rfl _

theorem join_from_left (x : MarkedObject E (intervalColor p q))
    (y : MarkedObject E (intervalColor q r)) (g : OrderedPair) :
    y.one ((stackUnaryExpression p q r (forkStrips g)).left x.closedExpression) = x.join y g :=
  ext (BinaryExpression.left_act ..)

theorem join_from_right (x : MarkedObject E (intervalColor p q))
    (y : MarkedObject E (intervalColor q r)) (g : OrderedPair) :
    x.one ((stackUnaryExpression p q r (forkStrips g)).right y.closedExpression) = x.join y g :=
  ext (BinaryExpression.right_act ..)

end MarkedObject

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

namespace MarkedObject
open Set

variable {Z : Type}
variable {s : SurfacePoints h Y} {i j k l : OrderedPair}

theorem steps_identityObject (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (p : SurfacePoints h Y) (n) (f : _ → Z) :
    Expression.restrictionsAlong (identityObject E p).closedExpression n f = ∅ :=
  Expression.steps_empty (unitPlacement p) (Set.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)) n
    f

theorem steps_join (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
    (g : OrderedPair) (n) (f : _ → Z) :
    Expression.restrictionsAlong (x.join y g).closedExpression n f =
      Expression.restrictionsAlong x.closedExpression n (f ∘ Prod.map id g.l.bandMap) ∪
      Expression.restrictionsAlong y.closedExpression n (f ∘ Prod.map id g.r.bandMap) := by
  exact ((stackUnaryExpression _ _ _ (forkStrips g)).steps x.closedExpression y.closedExpression
    (stackPlacement ..) rfl (stackPlacement_mem ..) (stackPlacement_mem ..) n f).trans (by
    rw [stackPlacement_l, stackPlacement_r]
    rfl)

private theorem compound {Z : Type} (a b : Interval) :
    (Prod.map id b.bandMap) ∘ (Prod.map (id : Z → Z) a.bandMap) =
      Prod.map id (b*a).bandMap := by
  funext z
  exact Prod.ext rfl (Subtype.ext (LittleDisks.LittleDisk.mul_f b a _).symm)

theorem join_assoc (h : CupCap.Align i j k l)
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
    (z : MarkedObject E (intervalColor r s)) :
    (x.join y i).join z j = x.join (y.join z l) k := by
  refine ext (Expression.ext_steps fun n => ?_)
  simp only [steps_join, Function.id_comp, union_assoc]
  erw [compound, compound, compound, compound, h.left, h.middle, h.right]

theorem identityObject_equivalent (x : MarkedObject E (intervalColor p q)) (h : i.r = j.l) :
    (identityObject E p).join x i = x.join (identityObject E q) j := by
  refine ext (Expression.ext_steps fun n => ?_)
  rw [steps_join, steps_join, steps_identityObject, steps_identityObject, h, empty_union,
      union_empty]

private theorem map_composite_markedTerm {a : NullaryArrow (s := incidenceDiagram h Y) p q}
    {b : NullaryArrow (s := incidenceDiagram h Y) q r}
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
    (g : OrderedPair)
    (hx : x.closedExpression.erase = (incidenceDiagramMarkingAssignment h Y).markedTermPin a)
    (hy : y.closedExpression.erase = (incidenceDiagramMarkingAssignment h Y).markedTermPin b) :
    (incidenceDiagramMarkingAssignment h Y).intervalColorRename.functor.map
      ((incidenceDiagram h Y).arrowColorComposition.composite a b).underlying =
      termArrow (x := ctx⟦⟧) (c := intervalColor p r) (x.join y g).closedExpression.erase :=
  (incidenceDiagramMarkingAssignment h Y).map_duo a b hx hy _

private theorem marked (x : MarkedObject E (intervalColor p q)) :
    (incidenceDiagramMarkingAssignment h Y).intervalColorRename.functor.map
      ((incidenceDiagram h Y).arrowColorComposition.generator x.mark).underlying =
      termArrow (x := ctx⟦⟧) (c := intervalColor p q) x.closedExpression.erase :=
  (incidenceDiagramMarkingAssignment h Y).map_pin x.mark

theorem join_identityObject_erase (x : MarkedObject E (intervalColor p q)) (g : OrderedPair) :
    (x.join (identityObject E q) g).closedExpression.erase = x.closedExpression.erase := by
  have e :
      (incidenceDiagram h Y).arrowColorComposition.composite x.mark
        (Seam.NullaryArrow.unit (s := incidenceDiagram h Y) q) =
      (incidenceDiagram h Y).arrowColorComposition.generator x.mark :=
    WordGrammar.single_output_ext (fun _ => rfl)
  have w :=
    map_composite_markedTerm (a := x.mark) (b := Seam.NullaryArrow.unit (s := incidenceDiagram h Y) q) x
      (identityObject E q) g rfl rfl
  rw [e, marked] at w
  exact congrArg (fun f => f.term (0 : Fin 1)) w.symm

end MarkedObject

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open EnhancedSewing PhasedTangle Collar SeamAction SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}

namespace EnhancedSewing.Seam.Split

variable {b : Bool}

def cylinderInclusion (u : SideAttachment b) : Y.X × Band → c.cutPiece.inside.X :=
  c.slot b ∘ Prod.map id u.intervalProfile.bandMap

lemma reparametrizationExists (u : SideAttachment b) :
    ∃ j : Embedding c.cutWindow c.cutWindow, c.Reparametrizes j.ambient.f u.profiles := by
  cases b
  · exact ⟨_, (c.realizeRight_both 0 0 0 u).legs.reparametrization⟩
  exact ⟨_, (c.realizeLeft_both 0 0 0 u).legs.reparametrization⟩

def shift (u : SideAttachment b) : Embedding c.cutWindow c.cutWindow :=
  (c.reparametrizationExists u).choose

def interiorShift (u : SideAttachment b) := (c.shift u).ambient.f

lemma interiorShift_reparametrizes (u : SideAttachment b) :
    c.Reparametrizes (c.interiorShift u) u.profiles :=
  (c.reparametrizationExists u).choose_spec

lemma interiorShift_same {u v : SideAttachment b} (h : u.profile = v.profile) :
    c.interiorShift u = c.interiorShift v :=
  (c.interiorShift_reparametrizes u).unique (by
    rw [show u.profiles = v.profiles from funext fun i => by
      cases i <;> cases b <;> first | rfl | exact h]
    exact c.interiorShift_reparametrizes v)

lemma interiorShift_cylinderInclusion {a : Bool} (u : SideAttachment a) (v : SideAttachment b)
    (h : a ≠ b) :
    c.interiorShift u ∘ c.cylinderInclusion v = c.cylinderInclusion v := by
  have e : u.profiles b = 1 := by cases a <;> cases b <;> first | rfl | cases h rfl
  funext ⟨y, t⟩
  change c.interiorShift u (c.slot b _) = _
  rw [(c.interiorShift_reparametrizes u).slot, e]
  rfl

lemma interiorShift_comm (u : SideAttachment true) (v : SideAttachment false) :
    c.interiorShift u ∘ c.interiorShift v = c.interiorShift v ∘ c.interiorShift u := by
  have h : u.profiles * v.profiles = v.profiles * u.profiles := by
    funext b
    cases b <;> rfl
  refine ((c.interiorShift_reparametrizes u).comp (c.interiorShift_reparametrizes v)).unique ?_
  rw [h]
  exact (c.interiorShift_reparametrizes v).comp (c.interiorShift_reparametrizes u)

def actLeft (a : MarkedObject E (intervalColor p q)) (x : MarkedObject E (c.cutColor q r))
    (u : SideAttachment true) :
    MarkedObject E (c.cutColor p r) :=
  a.two (c.leftOperation p q r u) x

def actRight (a : MarkedObject E (intervalColor q r)) (x : MarkedObject E (c.cutColor p q))
    (u : SideAttachment false) :
    MarkedObject E (c.cutColor p r) :=
  a.two (c.rightOperation p q r u) x

variable {Z : Type}

lemma steps_actLeft (a : MarkedObject E (intervalColor p q)) (x : MarkedObject E (c.cutColor q r))
    (u : SideAttachment true) (l) (f : _ → Z) :
    Expression.restrictionsAlong (c.actLeft a x u).closedExpression l f =
      Expression.restrictionsAlong a.closedExpression l (f ∘ c.cylinderInclusion u) ∪
      Expression.restrictionsAlong x.closedExpression l (f ∘ c.interiorShift u) :=
  let h := c.realizeLeft_both p q r u
  ((c.leftOperation p q r u).steps _ _ (c.realizeLeft ..) rfl (h.mem _) (h.mem _) l f).trans
    (by rw [h.legs.slot_eq_reparametrized, h.legs.reparametrization.unique (c.interiorShift_reparametrizes u)]; rfl)

lemma steps_actRight (a : MarkedObject E (intervalColor q r)) (x : MarkedObject E (c.cutColor p q))
    (u : SideAttachment false) (l) (f : _ → Z) :
    Expression.restrictionsAlong (c.actRight a x u).closedExpression l f =
      Expression.restrictionsAlong a.closedExpression l (f ∘ c.cylinderInclusion u) ∪
      Expression.restrictionsAlong x.closedExpression l (f ∘ c.interiorShift u) :=
  let h := c.realizeRight_both p q r u
  ((c.rightOperation p q r u).steps _ _ (c.realizeRight ..) rfl (h.mem _) (h.mem _) l f).trans
    (by rw [h.legs.slot_eq_reparametrized, h.legs.reparametrization.unique (c.interiorShift_reparametrizes u)]; rfl)

lemma left_right_comm {s : SurfacePoints h Y} (a : MarkedObject E (intervalColor p q))
    (x : MarkedObject E (c.cutColor q r))
    (a' : MarkedObject E (intervalColor r s)) (u : SideAttachment true) (v : SideAttachment false) :
    c.actLeft a (c.actRight a' x v) u = c.actRight a' (c.actLeft a x u) v := by
  refine MarkedObject.ext (Expression.ext_steps fun l => ?_)
  simp only [c.steps_actLeft, c.steps_actRight, id_comp]
  rw [c.interiorShift_cylinderInclusion u v (by decide), c.interiorShift_cylinderInclusion v u
      (by decide), c.interiorShift_comm u v,
    union_left_comm]

def closeObject (x : MarkedObject E (c.cutColor p p)) : MarkedObject E σ.ambient :=
  x.one (c.closeOperation p)

lemma steps_close (x : ClosedExpression (c.cutColor p p)) (l) (f : _ → Z) :
    Expression.restrictionsAlong ((c.closeOperation p).act x) l f = Expression.restrictionsAlong x l
      (f ∘ c.join.f) := by
  rw [← c.realizeClose_leg p]
  exact (c.closeOperation p).steps x (c.realizeClose p) rfl (c.realizeClose_mem p _) l f

lemma steps_closeObject (x : MarkedObject E (c.cutColor p p)) (l) (f : _ → Z) :
    Expression.restrictionsAlong (c.closeObject x).closedExpression l f =
      Expression.restrictionsAlong x.closedExpression l (f ∘ c.join.f) :=
  c.steps_close x.closedExpression ..

lemma clip_left (p q : SurfacePoints h Y) (u : ClosingLayout) (v : SideAttachment true) :
    termArrow (x := ctx⟦intervalColor p q, c.cutColor q p⟧) (c := σ.ambient)
        (c.clipOperation p q u).expression.erase =
    termArrow (c := c.cutColor p p) (c.leftOperation p q p v).expression.erase ≫
      termArrow (c.closeOperation p).expression.erase := by
  have e := (c.rename (incidenceDiagramMarkingAssignment h Y)).functor.map_comp
    (@Seam.left (incidenceDiagram h Y) p q p).underlying (@Seam.close (incidenceDiagram h Y) p trivial).underlying
  rw [c.map_left _ v, c.map_close] at e
  exact (c.map_clip (incidenceDiagramMarkingAssignment h Y) u p q trivial).symm.trans e

lemma clip_right_erased (x : ClosedExpression (c.cutColor q p)) (u : ClosingLayout)
    (v : SideAttachment true) :
    termArrow (x := ctx⟦intervalColor p q⟧) (c := σ.ambient)
      ((c.clipOperation p q u).right x).expression.erase =
    termArrow (c := c.cutColor p p) ((c.leftOperation p q p v).right x).expression.erase ≫
      termArrow (c.closeOperation p).expression.erase := by
  rw [BinaryExpression.erased_right, BinaryExpression.erased_right, c.clip_left p q u v,
      Category.assoc]

end EnhancedSewing.Seam.Split

namespace Collar.BinaryExpression
variable {j k l : BoundaryColor h}

lemma erase_play (t : BinaryExpression j k l) (a : ClosedExpression j) (x : ClosedExpression k) :
    termArrow (x := ctx⟦⟧) (c := l) (t.act a x).erase =
    constantPair (a := j) (b := k) a.erase x.erase ≫ termArrow t.expression.erase := by
  rw [← erase_geometricArrow, geometricArrow_act, Functor.map_comp, erase_geometricPair,
      classPair_eq, erase_geometricArrow]

lemma erase_play_eq {t t' : BinaryExpression j k l} (a : ClosedExpression j)
    (x : ClosedExpression k)
    (e : termArrow (x := ctx⟦j, k⟧) (c := l) t.expression.erase = termArrow t'.expression.erase) :
    (t.act a x).erase = (t'.act a x).erase := by
  have h := t.erase_play a x
  rw [e, ← t'.erase_play] at h
  exact congrArg (fun f => f.term (0 : Fin 1)) h

end Collar.BinaryExpression

namespace EnhancedSewing.Seam.Split

lemma erase_actLeft (a : MarkedObject E (intervalColor p q)) (x : MarkedObject E (c.cutColor q r))
    (u v : SideAttachment true) :
    (c.actLeft a x u).closedExpression.erase = (c.actLeft a x v).closedExpression.erase :=
  BinaryExpression.erase_play_eq (t := c.leftOperation p q r u) (t' := c.leftOperation p q r v)
    a.closedExpression x.closedExpression ((c.map_left (incidenceDiagramMarkingAssignment h Y) u p q
          r).symm.trans (c.map_left (incidenceDiagramMarkingAssignment h Y) v p q r))

lemma erase_actRight (a : MarkedObject E (intervalColor q r)) (x : MarkedObject E (c.cutColor p q))
    (u v : SideAttachment false) :
    (c.actRight a x u).closedExpression.erase = (c.actRight a x v).closedExpression.erase :=
  BinaryExpression.erase_play_eq (t := c.rightOperation p q r u) (t' := c.rightOperation p q r v)
    a.closedExpression x.closedExpression ((c.map_right (incidenceDiagramMarkingAssignment h Y) u p
          q r).symm.trans (c.map_right (incidenceDiagramMarkingAssignment h Y) v p q r))

end EnhancedSewing.Seam.Split

end

end OAI.Geometry.Skein
