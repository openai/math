import OAI.CategoryTheory.DG.DerivedBimodule.TensorBaseChange
import OAI.CategoryTheory.HorizontalBar.MarkedFactorization
import OAI.Geometry.ExoticSphere.BigradedTrace.ClassicalComparison
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredSplitting
import OAI.Geometry.ExoticSphere.BigradedTrace.RestrictionBimodule
import OAI.Geometry.ExoticSphere.BigradedTrace.VertexDenominators

/-!
The Segal splittings of filtered diagrams turn base change on individual colors into base change at
the joint.
-/

/-! Reading an operation as a pair of arrows of filtered objects. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG

variable {J : Type} [SmallCategory J] [HasProjections J] {x y : J} {f : x ⟶ y}

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

private def along (h : Active f) : SplitDiagram J C ⥤ ArrowDiagram C where
  obj X := arrowDiagram (X.map h)
  map g := ArrowDiagram.homMk (g.app x) (g.app y) (g.natural h)
  map_id X := NatTrans.ext (funext fun i => by fin_cases i <;> rfl)
  map_comp _ _ := NatTrans.ext (funext fun i => by fin_cases i <;> rfl)

variable [Relative C]

private lemma der (h : Active f) : Homotopical (along (C := C) h) := by
  intro _ _ g w i
  fin_cases i
  · exact w _
  · exact w _

variable {X Y : SplitDiagram J C}

private lemma along0 (h : Active f) (g : DerivedHom X Y) :
    hoEval 0 ((der h).map g) = SplitDiagram.derivedEval x g := by
  have u := HoAction.natural
    ((der (C := C) h).hoAction.trans (hoEval 0)) (SplitDiagram.derivedEval x)
    (fun _ => 𝟙 _) (by
      intro _ _ _
      rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho, hoEval_ho,
          SplitDiagram.derivedEval_ho, id_comp]
      exact comp_id _) g
  rw [id_comp] at u
  exact (comp_id _).symm.trans u

private lemma along1 (h : Active f) (g : DerivedHom X Y) :
    hoEval 1 ((der h).map g) = SplitDiagram.derivedEval y g := by
  have u := HoAction.natural
    ((der (C := C) h).hoAction.trans (hoEval 1)) (SplitDiagram.derivedEval y)
    (fun _ => 𝟙 _) (by
      intro _ _ _
      rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho, hoEval_ho,
          SplitDiagram.derivedEval_ho, id_comp]
      exact comp_id _) g
  rw [id_comp] at u
  exact (comp_id _).symm.trans u

end

def filteredMapOfActive (r : ComparisonDiagram J Unit) (h : Active f) :
    FilteredMap (r.evaluate x) (r.evaluate y) where
  firstMap := r.first.map h
  secondMap := r.second.map h
  comparison := (der h).lift.mapIso r.firstComparison
  left := along0 h r.firstComparison.hom
  right := along1 h r.firstComparison.hom

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.DG.SplitDiagram Joint

structure FilteredDiagram where
  ribbon : ComparisonDiagram (TermContext HandleColors) Unit
  segal : ribbon.second.Segal
  target : SplitDiagram (TermContext HandleColors) Morita.DGAlgebra
  split : target.Segal
  send : postObj IndexedDG.endAlgebra (postObj IndexedFiltered.zeroPiece ribbon.first) ⟶ target

namespace FilteredDiagram
variable (q : FilteredDiagram)

abbrev filtration := q.ribbon.secondGraded

abbrev filteredAlgebra (x : TermContext HandleColors) : FilteredAlgebra :=
  cover (q.ribbon.evaluate x) (ho (q.send.app x))

theorem filtration_segal : q.filtration.Segal :=
  q.segal.post IndexedFiltered.homotopical_secondGr

private def map : DerivedHom q.ribbon.gradedAlgebra q.target :=
  q.ribbon.algebraIso.hom ≫ ho q.send

lemma view_map (x) : (q.filteredAlgebra x).lift = derivedEval x q.map := by
  rw [map, HoAction.comp, q.ribbon.derivedEval_algebraIso, derivedEval_ho]
  rfl

open Functor.OplaxMonoidal
variable {x a b : TermContext HandleColors} {u : x ⟶ a} {v : x ⟶ b}

private lemma classic_split (c : Cuts u v) :
    q.ribbon.gradedAlgebra.split c =
      PointedCat.weightZero.map (q.filtration.split c) ≫ δ PointedCat.weightZero _ _ := by
  change IndexedDG.endAlgebra.map (IndexedFiltered.weightZero.map (q.filtration.split c) ≫
      δ IndexedFiltered.weightZero _ _) ≫ _ = _
  rw [Functor.map_comp, assoc]
  rfl

def unfoldAt (c : Cuts u v) :
    (q.filteredAlgebra x).Split (q.filteredAlgebra a) (q.filteredAlgebra b) where
  filtration := (q.filtration_segal c).isoHo
  C := (q.split c).isoHo
  sq := by
    rw [view_map, view_map, view_map, WeakEq.isoHo_hom, WeakEq.isoHo_hom,
      Homotopical.map_ho, derivedEval_split, view_pair, q.classic_split,
      ho_comp, assoc]
    rfl
  pointL := unitInclusion q.filtration a
  pointR := unitInclusion q.filtration b

def stack (n) : (q.filteredAlgebra singleSlot).Stack n (q.filteredAlgebra (bundle n)) :=
  match n with
  | 0 => .nil
      (@WeakEq.iso _ _ _ _ _ _ (q.filtration.unit bundle_empty).isIso_hom).isoHo
  | n+1 => .cons (q.unfoldAt (cut n)) (stack n)

private lemma cancel {C : Type*} [Category* C] [Relative C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (w : WeakEq g) :
    ho h ≫ w.isoHo.inv = ho f := by
  rw [← e, ho_comp, assoc, ← w.isoHo_hom, Iso.hom_inv_id, comp_id]

lemma key_stack {n} (i : Fin n) :
    (q.stack n).key i = ho (q.filtration.map (active_inclusion i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [stack, FilteredAlgebra.key_zero]
      exact cancel (split_zero q.filtration n) (q.filtration_segal _)
    | succ i =>
      rw [stack, FilteredAlgebra.key_succ, ih,
        FilteredAlgebra.Split.tail, ← assoc, ← ho_comp]
      exact cancel (split_succ q.filtration i) (q.filtration_segal _)

end FilteredDiagram
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Strict placement squares are base changes at the joint as well as individual colors. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open SlotAction OAI.CategoryTheory.DG.DerivedBimodule

namespace DiagramMap
variable {A B : HandleColors → Morita.DGAlgebra} {x : LabeledDiagram A} {y : LabeledDiagram B}

lemma run_unwrap (f : DiagramMap x y) (a) :
    f.run a ≫ inv (y.label a) = inv (x.label a) ≫ ho (f.f.app _) := by
  simp [run]

def realization (f : DiagramMap x y) (a) :
    ArrowPresentation (f.run a) (f.componentArrow ctx⟦a⟧) :=
  ⟨(asIso (x.label a)).symm, (asIso (y.label a)).symm, f.run_unwrap a⟩

lemma we_blank (f : DiagramMap x y) {b} (h : IsEmpty (Slot b)) :
    WeakEq (f.f.app b) := by
  have e : f.f.app b = (x.diagram.unit h).hom ≫ (y.diagram.unit h).inv := by
    rw [← f.f.unit h, assoc, Iso.hom_inv_id, comp_id]
  rw [e]
  exact WeakEq.iso _

end DiagramMap

variable {A C : HandleColors → Morita.DGAlgebra} {B D : SignedColor → Morita.DGAlgebra}
variable {k : LabeledDiagram B} {l : LabeledDiagram D}
variable {x : ChartComparison A k} {y : ChartComparison C l} {t : DiagramMap k l}

namespace ComparisonSquare

lemma comm_app (p : ComparisonSquare t x y) (b) :
    x.map.f.app b ≫ p.right.f.app b =
      p.left.f.app b ≫ y.map.f.app b :=
  congrArg (fun f => f.app b) p.comm

abbrev square (p : ComparisonSquare t x y) (b) :
    x.map.componentArrow b ⟶ y.map.componentArrow b :=
  ArrowDiagram.homMk (p.left.f.app b) (p.right.f.app b) (p.comm_app b)

lemma square_joint (p : ComparisonSquare t x y) (i hi) :
    ho (x.map.joint i hi) ≫ ho (p.square _) =
      ho (p.square _) ≫ ho (y.map.joint i hi) := by
  rw [← ho_comp, ← ho_comp]
  congr 1
  refine NatTrans.ext (funext fun j => ?_)
  fin_cases j
  · exact p.left.f.natural (Joint.active i hi)
  · exact p.right.f.natural (Joint.active i hi)

def shape (p : ComparisonSquare t x y) (a) :
    SquarePresentation (x.compare a) (p.classic a)
      (t.run (HandleColors.includeColor a)) (y.compare a)
      (ho (p.square ctx⟦a⟧)) where
  top := x.map.realization _
  bot := y.map.realization _
  left := by
    rw [hoEval_ho]
    exact p.left.run_unwrap _
  right := by
    rw [hoEval_ho, ← p.sync]
    exact p.right.run_unwrap _

lemma split (p : ComparisonSquare t x y)
    {b c d} {u : b ⟶ c} {v : b ⟶ d} (h : Cuts u v)
    (l : TwoSidedBaseChange (p.comm_app c)) (r : TwoSidedBaseChange (p.comm_app d)) :
    TwoSidedBaseChange (p.comm_app b) := by
  have cube : CommCube (p.comm_app b) (tensor_comm (p.comm_app c) (p.comm_app d))
      (x.classic.diagram.split h) (x.actual.diagram.split h)
      (y.classic.diagram.split h) (y.actual.diagram.split h) :=
    ⟨x.map.f.split _, p.right.f.split _, p.left.f.split _, y.map.f.split _⟩
  exact (cube.baseChange_iff (x.classic.segal h) (x.actual.segal h)
    (y.classic.segal h) (y.actual.segal h)).mpr (l.tensor r)

attribute [local instance] hasCofModel_alg

private lemma iff_aux
    {A B C D : Morita.DGAlgebra} {f : A ⟶ B} {g : C ⟶ D} {i : A ⟶ C} {j : B ⟶ D}
    (w : f ≫ j = i ≫ g) :
    ArrowBaseChange (ho (ArrowDiagram.homMk (s := arrowDiagram f) (t := arrowDiagram g) i j w)) ↔
      TwoSidedBaseChange w :=
  arrowBaseChange_ho_iff _

lemma bc_iff (p : ComparisonSquare t x y) (b) :
    ArrowBaseChange (ho (p.square b)) ↔ TwoSidedBaseChange (p.comm_app b) :=
  iff_aux _

end ComparisonSquare

namespace LocalizesComparison

variable {S : BigradedTrace.Denominators A} {p : ComparisonSquare t x y} [HasOreLocalization]

attribute [local instance] hasCofModel_alg

lemma bc_square (fr : Morita.FractionCalculus) (h : LocalizesComparison S p) (a) :
    ArrowBaseChange (ho (p.square ctx⟦a⟧)) :=
  (p.shape a).arrowBaseChange_localizesEnd_vert fr (h.classic a).localizes_homology
    (h.actual a).localizes_homology

lemma bc_joint (fr : Morita.FractionCalculus) (h : LocalizesComparison S p) (n : ℕ) :
    ArrowBaseChange (ho (p.square (Joint.bundle n))) := by
  rw [ComparisonSquare.bc_iff]
  induction n with
  | zero =>
    exact TwoSidedBaseChange.vert (p.left.we_blank Joint.bundle_empty)
      (p.right.we_blank Joint.bundle_empty) _
  | succ n ih =>
    exact p.split (Joint.cut n) ((p.bc_iff _).mp (h.bc_square fr .band)) ih

end LocalizesComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

open OAI.CategoryTheory.FilteredDG
namespace FilteredComparison
variable (w : FilteredComparison k m)

variable {C : HandleColors → Morita.DGAlgebra} {B : SignedColor → Morita.DGAlgebra}
  {l : LabeledDiagram B}
variable {t : DiagramMap k.raw l} {y : ChartComparison C l}
  (p : BigradedTrace.ComparisonSquare t w.classicalComparison.chartComparison y)

abbrev filteredDiagram : FilteredDiagram where
  ribbon := w.ribbon
  segal := w.segal2
  target := y.classic.diagram
  split := y.classic.segal
  send := p.left.f

lemma lift_filteredAlgebra (b : HandleColors) :
    (w.layerChart b).base.hom ≫ ((w.filteredDiagram p).filteredAlgebra ctx⟦b⟧).lift =
      p.classic b ≫ inv (y.classic.label b) := by
  refine Eq.trans ?_ (p.left.run_unwrap b).symm
  change (w.layerChart b).base.hom ≫ (w.run b).algebraIso.hom ≫ _ =
    inv (w.classic.label b) ≫ _
  rw [w.inv_classic, identifyBase, Iso.trans_hom, _root_.CategoryTheory.Category.assoc]

lemma place_leg (i hi j) :
    ((w.filteredDiagram p).stack (Joint.incidentSlots i).length).key j ≫
      ho (filteredMapOfActive w.ribbon (Joint.active i hi)).filtration =
      ho (w.ribbon.secondGraded.map
        (leg_active _ _ i hi (Joint.incidentSlot i j))) := by
  rw [FilteredDiagram.key_stack]
  exact (ho_comp _ _).symm.trans
    (congrArg ho (Joint.map_inclusion_op w.ribbon.secondGraded i hi j))

variable [HasOreLocalization]

def localChart (h : LocalizesComparison (w.classicalComparison.chartDenominators true) p)
    (b : HandleColors) :
    ((w.filteredDiagram p).filteredAlgebra ctx⟦b⟧).LocalChart a (shape b) where
  layerChart := w.layerChart b
  inverts dia x hx := by
    rw [w.lift_filteredAlgebra, quasiFunctorClass_comp, Morita.AlgebraMorphismClass.comp_algebraMap]
    refine ((h.classic b).localizes.inv x ?_).map _
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨_, degreeZeroDenominators_mono ?_ (by simp) hz, rfl⟩
    cases b with
    | band => exact Set.Subset.rfl
    | vertex i hi => exact w.classicalComparison.tight_pantDenominators i hi

def incidenceSquare (fr : Morita.FractionCalculus)
    (h : LocalizesComparison (w.classicalComparison.chartDenominators true) p) (i : Incidence.Seam) (hi) :
    IncidenceSquare a (ho (y.map.joint i hi)) where
  joint := w.ribbon.evaluate (Joint.ctx i)
  vertex := w.run (.vertex i hi)
  place := filteredMapOfActive w.ribbon (Joint.active i hi)
  west := p.square (Joint.ctx i)
  east := p.square ctx⟦.vertex i hi⟧
  west_bc := h.bc_joint fr _
  east_bc := h.bc_square fr _
  comm := p.square_joint i hi
  n := (Joint.incidentSlots i).length
  slot := (w.filteredDiagram p).filteredAlgebra Joint.singleSlot
  stack := (w.filteredDiagram p).stack _
  ann := w.localChart p h .band
  pants := w.localChart p h (.vertex i hi)
  order := (Joint.incidentSlot i).trans (w.order i hi)
  leg j := by
    rw [w.place_leg p]
    exact w.leg i hi _

end FilteredComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
