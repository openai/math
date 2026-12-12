import OAI.Geometry.Skein.Collar.CohomologyComparison
import OAI.Geometry.Skein.Collar.EquivariantComparison
import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram

/-!
Families over a fixed collar identify path transport in the comparison span with graded movie
evaluation.
-/

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {P Q : Topology.Prism}

abbrev constantContext (P : Topology.Prism) (x : TermContext (BoundaryColor h)) :
    TotalContext (FamilyColor h) :=
  (Collar.constantFamily h (op P)).obj (geometricContext x)

abbrev pull (f : Q ⟶ P) (x : TermContext (BoundaryColor h)) :
    constantContext P x ⟶ constantContext Q x :=
  Grothendieck.lift (IndexedSubstitution.indexedCat (FamilyColor h)) f.op
    (constantContext P x).fiber

lemma active_pull (f : Q ⟶ P) (x : TermContext (BoundaryColor h)) :
    Active (pull f x) :=
  Active.id (constantContext Q x).fiber

abbrev realizeSpatialConstantContext (P : Topology.Prism) (x : TermContext (BoundaryColor h)) :=
  (project h).obj (constantContext P x)

lemma project_pull (f : Q ⟶ P) (x : TermContext (BoundaryColor h)) :
    (project h).map (pull f x) = (realizeSpatialConstantContext P x).step f :=
  Index.ext rfl fun _ => ExpressionFamily.operation_var ..

abbrev singletonMap (P : Topology.Prism) (a : BoundaryColor h) :
    realizeSpatialConstantContext P ctx⟦a⟧ ⟶ singleton
      (SpatialAlgebra.constantFamily P a.background) :=
  projectComponent (realizeSpatialConstantContext P ctx⟦a⟧) (0 : Fin 1)

lemma active_singletonMap (P : Topology.Prism) (a : BoundaryColor h) :
    Active (singletonMap P a) := by
  apply lit_active
  rw [singletonMap, hasField_projectComponent]
  exact Set.eq_univ_of_forall fun i => Subsingleton.elim (α := Fin 1) i 0

open SpatialAlgebra.Index in
lemma step_comp_projectComponent (x : Index (allSignatures h)) (i : x.Pos) (f : Q ⟶ x.cell) :
    x.step f ≫ projectComponent (x.pull f) i = projectComponent x i ≫
      (singleton (x.colors i)).step f :=
  ext rfl fun j =>
    (operations_step_comp (x := x) f (projectComponent (x.pull f) i) j).trans <|
      ((operations_comp_step (projectComponent x i) f j).trans (Operation.pull_var ..)).symm

lemma project_singletonMap (f : Q ⟶ P) (a : BoundaryColor h) :
    (project h).map (ComparisonSpan.pull f ctx⟦a⟧) ≫ singletonMap Q a =
      singletonMap P a ≫ (singleton (SpatialAlgebra.constantFamily P a.background)).step f := by
  rw [project_pull]
  exact step_comp_projectComponent (realizeSpatialConstantContext P ctx⟦a⟧) (0 : Fin 1) f

variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (S : ComparisonSpan F E)

abbrev familyFiber (P : Topology.Prism) (a : BoundaryColor h) :=
  S.familyDiagram.obj (constantContext P ctx⟦a⟧)

def specialize (a : BoundaryColor h) (p : P) :
    S.familyFiber P a ⟶ S.pointDiagram.obj (geometricContext ctx⟦a⟧) :=
  S.familyDiagram.map (active_pull (Topology.Prism.const Topology.Prism.unit p) ctx⟦a⟧)

def right (P : Topology.Prism) (a : BoundaryColor h) :
    S.familyFiber P a ⟶ E.obj ctx⟦a⟧ :=
  S.classMap.app _

def left (P : Topology.Prism) (a : BoundaryColor h) :
    S.familyFiber P a ⟶ (fiber F (SpatialAlgebra.constantFamily P a.background)).toCategory :=
  S.spatialMap.app _ ≫ (SpatialAlgebra.labelledDiagram F).map (active_singletonMap P a) ≫ inv (enterFiber F _)

lemma specialize_classComparison (a : BoundaryColor h) (p : P) :
    S.specialize a p ≫ S.classComparison.app _ = S.right P a := by
  unfold right specialize
  erw [S.classMap.natural (active_pull (Topology.Prism.const Topology.Prism.unit p) ctx⟦a⟧)]
  change _ ≫ E.map (Active.id ctx⟦a⟧) = _
  erw [E.map_id, comp_id]

abbrev fiberInclusion (a : BoundaryColor h) := S.toGeometricFiber a ≫ enterPhasedFiber F a.site

@[reassoc]
lemma left_enter (P : Topology.Prism) (a : BoundaryColor h) :
    S.left P a ≫ enterFiber F (SpatialAlgebra.constantFamily P a.background) =
      S.spatialMap.app _ ≫ (SpatialAlgebra.labelledDiagram F).map (active_singletonMap P a) := by
  rw [left, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma specialize_fiberInclusion (a : BoundaryColor h) (p : P) :
    S.specialize a p ≫ S.fiberInclusion a =
      S.left P a ≫ sample F (SpatialAlgebra.constantFamily P a.background) p := by
  unfold specialize ComparisonSpan.fiberInclusion
  erw [← cancel_mono (toVertexFiber F a.background ≫ enterFiber F _), assoc, assoc,
    S.present_passage, S.spatialMap.natural_assoc
      (active_pull (Topology.Prism.const Topology.Prism.unit p) ctx⟦a⟧),
    assoc, sample_enter_assoc, fiberPull_enter, S.left_enter_assoc]
  congr 1
  change (SpatialAlgebra.labelledDiagram F).map ((tight_project h).active
    (active_pull (Topology.Prism.const Topology.Prism.unit p) ctx⟦a⟧)) ≫
    (SpatialAlgebra.labelledDiagram F).map (active_singletonMap Topology.Prism.unit a) = _
  rw [← SplitDiagram.map_comp, ← SplitDiagram.map_comp]
  simp only [project_singletonMap]

variable {a : BoundaryColor h} (u : P → ClosedExpression a) (hu : Expression.SmoothlyRealizable u)

def familyTerm : (constantContext P (h := h) ctx⟦⟧).fiber ⟶ (constantContext P ctx⟦a⟧).fiber :=
  ⟨Fin.cases (ExpressionFamily.fromSmoothlyRealizable u hu) (fun i => Fin.elim0 i),
    fun {_ _ _} _ _ => Subsingleton.elim (α := Fin 1) ..⟩

private lemma familyTerm_const (p : P) :
    ((IndexedSubstitution.indexedCat (FamilyColor h)).act
        (Topology.Prism.const Topology.Prism.unit p).op).map (familyTerm u hu) =
      (atPoint h (op Topology.Prism.unit)).raw.map (geometricArrow (u p)) := by
  refine TermContext.hom_ext fun i => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  exact ExpressionFamily.ext fun _ => rfl

def familyArrow : constantContext P (h := h) ctx⟦⟧ ⟶ constantContext P ctx⟦a⟧ :=
  (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (FamilyColor h)) (op P)).map
    (familyTerm u hu)

lemma familyArrow_pull (p : P) :
    familyArrow u hu ≫ ComparisonSpan.pull (Topology.Prism.const Topology.Prism.unit p) ctx⟦a⟧ =
      ComparisonSpan.pull (Topology.Prism.const Topology.Prism.unit p) _ ≫
        (atUnit h).map (geometricArrow (u p)) :=
  (Grothendieck.lift_nat _ _ _).trans (congrArg
    (fun f => ComparisonSpan.pull (Topology.Prism.const Topology.Prism.unit p) _ ≫
      (Grothendieck.fiberInclusion _ _).map f) (familyTerm_const u hu p))

private lemma vignette_pre {J : Type*} [Category* J] [HasProjections J]
    (B : SplitDiagram J DGCat) {x y z} (f : x ⟶ y) (g : y ⟶ z)
    (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    B.nullaryObject hx (f ≫ g) = B.nullaryObject hy g := by
  let := (HasObjectLabels.unique_obj B hy).some
  rw [B.nullaryObject_comp hx f (Active.of_isEmpty hy)]
  exact congrArg _ (Subsingleton.elim ..)

private lemma darkConstantContext : IsEmpty (Slot (constantContext P (h := h) ctx⟦⟧)) :=
  isEmpty_vacuum h

def familyObject : (S.familyFiber P a).Obj :=
  S.familyDiagram.nullaryObject darkConstantContext (familyArrow u hu)

lemma specialize_familyObject (p : P) :
    (S.specialize a p).obj (S.familyObject u hu) = S.closedLabel (u p) := by
  unfold specialize familyObject
  rw [← SplitDiagram.nullaryObject_comp, familyArrow_pull]
  exact vignette_pre _ _ _ darkConstantContext darkConstantContext

lemma left_familyObject (p : P) :
    ((S.left P a).obj (S.familyObject u hu)).get p = PhasedTangle.decoratedTangle (u p).wire :=
  (DGCat.obj_congr (S.specialize_fiberInclusion a p).symm _).trans (by
    change (S.fiberInclusion a).obj _ = _
    rw [specialize_familyObject]
    exact congrArg PhasedTangle.decoratedTangle (S.present_obj _))

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Opposite
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing
open OAI.CategoryTheory.DG.ArrowUnit
open OAI.CategoryTheory.DG.MarkedDG (strict)
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {P : Topology.Prism} {a : BoundaryColor h}
variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (S : ComparisonSpan F E)

lemma we_specialize (a : BoundaryColor h) (p : P) : WeakEq (S.specialize a p) := by
  rw [← WeakEq.left (S.we_classComparison _), S.specialize_classComparison]
  exact S.we_classMap _

variable (u : P → ClosedExpression a) (hu : Expression.SmoothlyRealizable u) (p q : P)

private abbrev start : (S.familyFiber P a).Obj :=
  S.familyObject (fun _ => u p) (.const _)

private lemma left_start :
    (S.left P a).obj (S.start u p) = constantObject (PhasedTangle.decoratedTangle (u p).wire) P :=
  ObjectFamily.ext (S.left_familyObject (fun _ => u p) _)

private lemma arrowUnit_eq_comparison {A B D : MarkedDG} (b₀ b₁ : A ⟶ B) (d : B ⟶ D)
    {t} (h : MarkedDG.Comparison (b₀ ≫ d) (b₁ ≫ d) t)
    {i j : A.Obj} {g} (hg : RepresentsIso (A := A.dg) i j g)
    (hp : b₀.arrowUnit g = 1) (k : t i = 1) :
    d.arrowUnit (b₁.arrowUnit g) = t j := by
  have u := h.natural_arrowUnit hg
  have e₀ : (b₀ ≫ d).arrowUnit g = 1 :=
    (MarkedDG.comp_arrowUnit b₀ d g).trans ((congrArg d.arrowUnit hp).trans (map_one d.arrowUnit))
  exact (MarkedDG.comp_arrowUnit b₁ d g).symm.trans <|
    show (b₁ ≫ d).arrowUnit g = t j from by
      conv at u =>
        lhs; rw [k, one_mul]
      conv at u =>
        rhs; rw [e₀, one_mul]
      exact u

private lemma arrowUnit_eq_comparison_of_square {A B C D : DGCat} (b₀ b₁ : A ⟶ B) (c : A ⟶ C)
    (d : B ⟶ D) (f f' : C ⟶ D) (e : b₀ ≫ d = c ≫ f) (e' : b₁ ≫ d = c ≫ f')
    {t} (h : MarkedDG.Comparison (strict f) (strict f') t)
    {i j : A.Obj} {g} (hg : RepresentsIso (A := A.marked.dg) i j g)
    (hp : (strict b₀).arrowUnit g = 1)
    (k : t (c.obj i) = 1) :
    (strict d).arrowUnit ((strict b₁).arrowUnit g) = t (c.obj j) := by
  have v := h.pre (strict c)
  rw [← MarkedDG.strict_comp, ← MarkedDG.strict_comp, ← e, ← e',
    MarkedDG.strict_comp, MarkedDG.strict_comp] at v
  exact arrowUnit_eq_comparison _ _ _ v hg hp k

private lemma fiberInclusion_specialize_eq_prismTransport {g}
    (hg : RepresentsIso (S.start u p) (S.familyObject u hu) g)
    (hp : (strict (S.specialize a p)).arrowUnit g = 1) :
    (strict (S.fiberInclusion a)).arrowUnit ((strict (S.specialize a q)).arrowUnit g) =
      S.isLocal.prismTransport p q ((S.left P a).obj (S.familyObject u hu)) := by
  refine arrowUnit_eq_comparison_of_square (S.specialize a p) (S.specialize a q) (S.left P a) (S.fiberInclusion a)
    _ _ (S.specialize_fiberInclusion a p) (S.specialize_fiberInclusion a q) (S.isLocal.via_prismTransport a.background p q) hg hp ?_
  erw [left_start]
  exact S.isLocal.prismTransport_constantObject ..

private lemma pointDiagram_tone :
    ∃ g, RepresentsIso (S.closedLabel (u p)) (S.closedLabel (u q)) g ∧
      (strict (S.classComparison.app _)).arrowUnit g = 1 ∧
      (strict (S.fiberInclusion a)).arrowUnit g =
        S.isLocal.prismTransport p q ((S.left P a).obj (S.familyObject u hu)) := by
  obtain ⟨g, hg, eq⟩ :=
    ((MarkedDG.dk_strict _).mpr (S.we_specialize a p)).qff.arrowUnit_surj
      (i := S.start u p) (j := S.familyObject u hu)
      (n := 1) (by exact representsIso_one.mpr ((S.specialize_familyObject (fun _ => u p) (.const _) p).trans
        (S.specialize_familyObject u hu p).symm))
  refine ⟨_, ?_, ?_, S.fiberInclusion_specialize_eq_prismTransport u hu p q hg eq⟩
  · have k := (strict (S.specialize a q)).representsIso hg
    erw [MarkedDG.strict_obj, start,
      S.specialize_familyObject (fun _ => u p) (.const _) q, specialize_familyObject] at k
    exact k
  · erw [← MarkedDG.comp_arrowUnit, ← MarkedDG.strict_comp, S.specialize_classComparison,
        ← S.specialize_classComparison a p,
      MarkedDG.strict_comp, MarkedDG.comp_arrowUnit, eq, map_one]

abbrev toSpatial (a : BoundaryColor h) := S.toGeometric a ≫ enterPhasedFiber F a.site

lemma closedFiber_tone (n : ObjectFamily (SpatialAlgebra.constantFamily P a.background))
    (hn : ∀ t, n.get t = PhasedTangle.decoratedTangle (u t).wire)
    (hu : Expression.SmoothlyRealizable u) :
    ∃ g : ArrowUnit (S.closedFiber a), RepresentsIso (u p) (u q) g ∧
      (strict (S.toClasses a)).arrowUnit g = 1 ∧
      (strict (S.toSpatial a)).arrowUnit g = S.isLocal.prismTransport p q n := by
  obtain ⟨b, hb, b1, bt⟩ := S.pointDiagram_tone u hu p q
  obtain ⟨g, hg, eq⟩ :=
    ((MarkedDG.dk_strict _).mpr (S.we_includeClosedFiber a)).qff.arrowUnit_surj
      (i := u p) (j := u q) (n := b) (by exact hb)
  refine ⟨_, hg, ?_, ?_⟩
  · erw [S.toClasses_eq, MarkedDG.strict_comp, MarkedDG.comp_arrowUnit, eq]
    exact b1
  · have en : (S.left P a).obj (S.familyObject u hu) = n :=
      ObjectFamily.ext (fun t => (S.left_familyObject u hu t).trans (hn t).symm)
    erw [toSpatial, S.toGeometric_eq, assoc, MarkedDG.strict_comp, MarkedDG.comp_arrowUnit, eq,
        ← en]
    exact bt

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein.Collar.ComparisonSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.ArrowMonoid OAI.CategoryTheory.DG.ArrowUnit
open OAI.CategoryTheory.DG.MarkedDG (strict)
open OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {a : BoundaryColor h}
variable {F : GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (S : ComparisonSpan F E)

private lemma unit_labelField {I : Type} {D : Morita.IndexedCategory I} {x y} (z : D.cohomHom x y)
    (e : tag z = 1) :
    HEq z (D.one x) := by
  obtain rfl := endpoints z e
  exact heq_of_eq (tag_inj (e.trans (tag_one _).symm))

private lemma toSpatial_labelField {x y : ClosedExpression a} (z : (S.closedFiber a).cohomHom x y) :
    (strict (S.toSpatial a)).monoidMap (tag z) =
      tag (A := actual F a.background) (i := decoratedTangle x.wire) (j := decoratedTangle y.wire)
        (mapH ((S.toGeometric a).map x y) z) := by
  exact congrArg (tag (A := actual F a.background) (i := decoratedTangle x.wire)
      (j := decoratedTangle y.wire))
    (MarkedDG.strict_map (S.toSpatial a) z)

private lemma transferHomology_closedExpression (x y : ClosedExpression a)
    (z : (S.closedFiber a).cohomHom x y)
    (wing : (strict (S.toClasses a)).monoidMap (tag z) = 1)
    (m : (actual F a.background).cohomHom (decoratedTangle x.wire) (decoratedTangle y.wire))
    (e : tag m = (strict (S.toSpatial a)).monoidMap (tag z)) :
    HEq (S.transferHomology (x.markedObject E) (y.markedObject E) m)
      ((Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one (x.markedObject E).label) := by
  obtain rfl := tag_inj (e.trans (S.toSpatial_labelField z))
  erw [S.transferHomology_pin_closedExpression x y z]
  refine unit_labelField (D := Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧))
    (x := (x.markedObject E).label) (y := (y.markedObject E).label) _ ?_
  erw [MarkedDG.Hom.monoidMap_tag, MarkedDG.strict_map] at wing
  exact wing

private lemma transferHomology_closedFiber (x y : ClosedExpression a)
    (g : ArrowUnit (S.closedFiber a)) (hg : RepresentsIso x y g)
    (wing : (strict (S.toClasses a)).arrowUnit g = 1)
    (m : (actual F a.background).cohomHom (decoratedTangle x.wire) (decoratedTangle y.wire))
    (e : tag m = ↑((strict (S.toSpatial a)).arrowUnit g)) :
    HEq (S.transferHomology (x.markedObject E) (y.markedObject E) m)
      ((Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one (x.markedObject E).label) := by
  obtain ⟨z, rfl⟩ := hg
  exact S.transferHomology_closedExpression x y z.val (congrArg Units.val wing) m e

theorem transferHomology_motion (x y : MarkedObject E a) (j : ObjectPath (decoratedTangle x.wire)
      (decoratedTangle y.wire))
    (h : IsRealizedPath x.closedExpression y.closedExpression j.curve) :
    HEq (S.transferHomology x y (S.isLocal.says_pathTransport j).iso.val)
      ((Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one x.label) := by
  rcases x with ⟨x, _, rfl, _, rfl⟩
  rcases y with ⟨y, _, rfl, _, rfl⟩
  obtain ⟨u, hu, hx, hy, e⟩ := h
  change _ = x at hx
  change _ = y at hy
  subst x y
  obtain ⟨g, hg, w, f⟩ := S.closedFiber_tone u 0 1 (objectOverPath j) (fun t => (e t).symm) hu
  exact S.transferHomology_closedFiber (u 0) (u 1) g hg w (S.isLocal.says_pathTransport j).iso.val
    (congrArg Units.val ((S.isLocal.says_pathTransport j).arrowUnit_iso.trans f.symm))

end

end OAI.Geometry.Skein.Collar.ComparisonSpan

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle SpatialAlgebra CylinderMovie BallGerm
open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG

variable {S : PhasePair} {R : S.Reflection}
variable {K : BallOperations} [HasMovieOperations] {r : FilmEvaluation K R.diskAction}

def SpatialAlgebra.EvaluatesPaths (P : GradedEvaluation r) : Prop :=
  ∀ {h : PhaseMode} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}
    (j : ObjectPath (decoratedTangle x) (decoratedTangle y)),
    P.evaluate (j.trace K) = ((S.isLocal h).says_pathTransport j).iso.val

namespace Collar.EquivariantModel

omit [HasMovieOperations] in
private lemma after {h} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}
    {X Y : Cochain} (f : WireMovie K x y → Morita.Cohomology X)
    (hf : BallGerm.RespectsRelations f) (L : Morita.CohomologyMap X Y) :
    BallGerm.RespectsRelations fun z => L (f z) where
  motion hz := congrArg L (hf.motion hz)
  swap hz := (congrArg L (hf.swap hz)).trans (map_smul ..)
  edit hz := (congrArg L (hf.edit hz)).trans (by rw [map_add, map_smul, map_smul])

variable (M : EquivariantModel R) {P : GradedEvaluation r} (ρ : EvaluatesPaths P)

def movieEvaluation (h : PhaseMode) : MovieEvaluation K (M.classDiagram h) where
  evaluate x y z := (M.comparisonSpan h).transferHomology x y (P.evaluate z)
  honest x y := after _ (P.respectsRelations x.wire y.wire) _
  degree x y z := ((M.comparisonSpan h).transferHomology x y).graded (P.grading z)
  idle x := by
    rw [P.idle]
    exact (M.comparisonSpan h).transferHomology_one x
  splice x y z g f := by
    rw [P.splice]
    exact (M.comparisonSpan h).transferHomology_mul x y z _ _
  evaluate_placeUnary t x y f := by
    rw [P.placeUnary]
    exact (M.comparisonSpan h).transferHomology_unaryExpression t _ (R.diskAction_unary_markedMap _) _ _ _
  motion x y j hj := by
    rw [ρ j]
    exact (M.comparisonSpan h).transferHomology_motion x y j hj

end Collar.EquivariantModel

end

end OAI.Geometry.Skein
