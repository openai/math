import OAI.CategoryTheory.BigradedDG.Morita.MoritaClasses
import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.ModuleRealization
import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.NamedLifts
import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Comparison with chamber hulls identifies the operations at individual colors and detects
compatibility with phase erasure.
-/

namespace OAI.Geometry.Skein.Collar

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass EnhancedSewing

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}

set_option genInjectivity false in

structure HullComparison (D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (F : TangleOperad.PerfectAction H R) (P : F.action.OperadLaws) where
  read {h : PhaseMode} (a : BoundaryColor h) :
    ((D h).obj ctx⟦a⟧).bundled ⥤ₕ (H.hull (R.C a.site)).category
  fullyFaithful {h : PhaseMode} (a : BoundaryColor h) : (read a).underlying.FullyFaithful
  essSurj {h : PhaseMode} (a : BoundaryColor h) (y) :
    ∃ x, (H.hull (R.C a.site)).category.Isomorphic ((read a).obj x) y
  mark {h : PhaseMode} {a : BoundaryColor h} (s : ClosedExpression a) :
    (H.hull (R.C a.site)).category.Isomorphic
      ((read a).obj ((D h).closedTermValue (c := a) s.erase))
      ((H.hull (R.C a.site)).includeObj s.wire)

  two {h : PhaseMode} {a b c : BoundaryColor h} (t : BinaryExpression a b c) :
    strict ((D h).map t.erased) ≫ᵀ (read c).quasiFunctorClass =
      strict ((D h).splitPartition (ContextPartition.first a ctx⟦b⟧)) ≫ᵀ
      (read a).quasiFunctorClass.prod (read b).quasiFunctorClass ≫ᵀ (P.inducedFunctorTwo t.two).quasiFunctorClass

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  {F : TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}

def HullComparison.Dim (e : HullComparison D F P)
    (k : D .lifted ⟶ (forget .lifted).preservesSlots.toPreservesCuts.pullObj (D .bare)) : Prop :=
  ∀ (a : BoundaryColor .lifted),
    strict (k.app ctx⟦a⟧) ≫ᵀ (e.read a.forget).quasiFunctorClass =
      (e.read a).quasiFunctorClass ≫ᵀ (F.action.forgetPhase
          (TangleOperad.Color.ofBoundary a.site)).quasiFunctorClass

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.HullComparison

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass EnhancedSewing

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
variable {h : PhaseMode} {a b c : BoundaryColor h}

abbrev entry (Z : LiftedAction (D h)) (A : Relabeling (Z.categories (atom a))) :
    A.category.dgCategory ⟶ (D h).obj ctx⟦a⟧ :=
  A.forget ≫ Z.inc (atom a)

variable (e : HullComparison D F P) (Z : LiftedAction (D h))
  (A : Relabeling (Z.categories (atom a)))

lemma fullyFaithful_entry : FullyFaithful (entry Z A) :=
  FullyFaithful.comp ((DGCat.qff_iff_quasiFunctor _).mpr A.forgetOnHomology_ff) (Z.fullyFaithful _)

lemma onto_entry : Function.Surjective (entry Z A).obj :=
  (Z.all a).comp A.key.surjective

def toHull : A.category ⥤ₕ (H.hull (R.C a.site)).category :=
  (e.read a).after (inducedFunctor (entry Z A))

private lemma postFF {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} (g : T ⥤ₕ U)
    (f : S ⥤ₕ T)
    (hg : g.underlying.FullyFaithful) (hf : f.underlying.FullyFaithful) :
    (g.after f).underlying.FullyFaithful := by
  intro x y
  change Function.Bijective ((g.after f).mapCohomology (x := x) (y := y))
  rw [funext (g.after_h _)]
  exact (hg _ _).comp (hf _ _)

lemma toHull_ff : (e.toHull Z A).underlying.FullyFaithful :=
  postFF (e.read a) (inducedFunctor (entry Z A)) (e.fullyFaithful a)
    ((DGCat.qff_iff_quasiFunctor _).mp (fullyFaithful_entry Z A))

lemma toHull_ess (y) :
    ∃ x, (H.hull (R.C a.site)).category.Isomorphic ((e.toHull Z A).obj x) y := by
  obtain ⟨z, p⟩ := e.essSurj a y
  obtain ⟨x, rfl⟩ := onto_entry Z A z
  exact ⟨x, p⟩

lemma toHull_mark (x) (s : ClosedExpression a)
    (hs : (entry Z A).obj x = (D h).closedTermValue (c := a) s.erase) :
    (H.hull (R.C a.site)).category.Isomorphic
      ((e.toHull Z A).obj x) ((H.hull (R.C a.site)).includeObj s.wire) := by
  change (H.hull _).category.Isomorphic ((e.read _).obj ((entry Z A).obj x)) _
  rw [hs]
  exact e.mark s

private lemma cut :
    (D h).splitPartition (ContextPartition.first a ctx⟦b⟧) = split (D h) (atom a) (atom b) := by
  have l : (ContextPartition.first a ctx⟦b⟧).fst = Contexts.fst (atom a) (atom b) :=
    TermContext.hom_ext (fun i => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl)
  have r : (ContextPartition.first a ctx⟦b⟧).snd = Contexts.snd (atom a) (atom b) :=
    TermContext.hom_ext (fun i => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl)
  unfold SplitDiagram.splitPartition split
  simp only [l, r]

variable
  (B : Relabeling (Z.categories (atom b))) (C : Relabeling (Z.categories (atom c)))
  (t : BinaryExpression a b c)
  (q : (atom a ++ atom b).env ⟶ (atom c).env)
  (hq : q.underlying = termArrow (c := c) t.expression.erase)
  (f : A.category → B.category → C.category)
  (hf : ∀ x y, C.key (f x y) = (Z.contextAction.two q) (A.key x) (B.key y))

include hq

private lemma bare_step :
    (Z.contextAction.two q).op.quasiFunctorClass ≫ᵀ strict (Z.inc (atom c)) ≫ᵀ
      (e.read c).quasiFunctorClass =
      (strict (Z.inc (atom a)) ≫ᵀ (e.read a).quasiFunctorClass).prod
        (strict (Z.inc (atom b)) ≫ᵀ (e.read b).quasiFunctorClass) ≫ᵀ
          (P.inducedFunctorTwo t.two).quasiFunctorClass := by
  have step := congrArg QuasiFunctorClass.marked (Z.two_named q)
  have pair := congrArg QuasiFunctorClass.marked (Z.pair_named (atom a) (atom b))
  simp only [marked_comp, marked_prod] at step pair
  simp only [hq] at step
  erw [← assoc, step, assoc, assoc, e.two t, cut]
  erw [← assoc (strict _), ← assoc, pair, ← assoc, prod_seq]
  rfl

omit hq in
private lemma dressed_step :
    (A.binary B C (Z.contextAction.two q) f hf).op.quasiFunctorClass ≫ᵀ strict C.forget =
      (strict A.forget).prod (strict B.forget) ≫ᵀ (Z.contextAction.two q).op.quasiFunctorClass :=
  congrArg QuasiFunctorClass.marked (A.binary_named B C (Z.contextAction.two q) f hf)

omit hq in
lemma toHull_trot : (e.toHull Z A).quasiFunctorClass =
    strict A.forget ≫ᵀ strict (Z.inc (atom a)) ≫ᵀ (e.read a).quasiFunctorClass := by
  rw [← assoc, ← strict_comp]
  rfl

lemma toHull_two :
    ((e.toHull Z C).after (A.binary B C (Z.contextAction.two q) f hf).op).quasiFunctorClass =
      ((P.inducedFunctorTwo t.two).after ((e.toHull Z A).tensor
            (e.toHull Z B))).quasiFunctorClass := by
  rw [after_quasiFunctorClass, after_quasiFunctorClass, tensor_quasiFunctorClass, toHull_trot,
      toHull_trot, toHull_trot,
    ← assoc, dressed_step, assoc, bare_step e Z t q hq, ← assoc, prod_seq]

end

end OAI.Geometry.Skein.Collar.HullComparison

namespace OAI.Geometry.Skein.Collar.HullComparison

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory EnhancedSewing

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
variable (e : HullComparison D F P) {h : PhaseMode} (Z : LiftedAction (D h))
variable {d : SplitSeam.{0}} {s : d.Slot → BoundaryColor h} (r : SubstitutionMap s)

local notation "T" => Z.contextAction.composition r
local notation "E" => Z.contextAction.leftAction r

abbrev inIntervalColor (p q : d.Node) :
    (T).hom p q ⥤ₕ (H.hull (R.C (s (.arrow p q)).site)).category :=
  e.toHull Z (a := s (.arrow p q)) (T).relabeling

abbrev inEast (i : d.East) (p : d.Node) :
    (E i).module p ⥤ₕ (H.hull (R.C (s (.east i p)).site)).category :=
  e.toHull Z (a := s (.east i p)) (E i).relabeling

lemma act_act {p q u}
    (t : BinaryExpression (s (.arrow p q)) (s (.arrow q u)) (s (.arrow p u)))
    (hq : r.functor.map (SplitSeam.composeArrows p q u).underlying = termArrow t.expression.erase) :
    ((e.inIntervalColor Z r p u).after (T).compose.op).quasiFunctorClass =
    ((P.inducedFunctorTwo t.two).after
      ((e.inIntervalColor Z r p q).tensor (e.inIntervalColor Z r q u))).quasiFunctorClass :=
  e.toHull_two Z (T).relabeling (T).relabeling (T).relabeling t
    (r.activeFunctor.map (SplitSeam.composeArrows p q u)) hq (T).make
    ((T).key_compose (p := p) (q := q) (r := u))

lemma act_east {i p q}
    (t : BinaryExpression (s (.arrow p q)) (s (.east i q)) (s (.east i p)))
    (hq : r.functor.map (SplitSeam.actEast i p q).underlying = termArrow t.expression.erase) :
    ((e.inEast Z r i p).after (E i).actLeft.op).quasiFunctorClass =
    ((P.inducedFunctorTwo t.two).after
      ((e.inIntervalColor Z r p q).tensor (e.inEast Z r i q))).quasiFunctorClass :=
  e.toHull_two Z (T).relabeling (E i).relabeling (E i).relabeling t
    (r.activeFunctor.map (SplitSeam.actEast i p q)) hq (E i).make
    ((E i).key_actLeft (p := p) (q := q))

variable (i : d.West) {J : Type} (k : J → d.East) (hk : ∀ j, d.canJoin i (k j))
local notation "V" => Z.contextAction.rightActionOn r i k hk

abbrev inWest (p : d.Node) :
    (V).module p ⥤ₕ (H.hull (R.C (s (.west i p)).site)).category :=
  e.toHull Z (a := s (.west i p)) (V).relabeling

abbrev inJoint (j : J) :
    (V).target j ⥤ₕ (H.hull (R.C (s (.join i (k j) (hk j))).site)).category :=
  e.toHull Z (a := s (.join i (k j) (hk j))) (.identity ((V).target j))

lemma west_east {p} (j : J)
    (t : BinaryExpression (s (.west i p)) (s (.east (k j) p)) (s (.join i (k j) (hk j))))
    (hq : r.functor.map (SplitSeam.join p (hk j)).underlying = termArrow t.expression.erase) :
    ((e.inJoint Z r i k hk j).after ((V).pairModules j).op).quasiFunctorClass =
    ((P.inducedFunctorTwo t.two).after
      ((e.inWest Z r i k hk p).tensor (e.inEast Z r (k j) p))).quasiFunctorClass :=
  e.toHull_two Z (V).relabeling (E (k j)).relabeling (.identity ((V).target j)) t
    (r.activeFunctor.map (SplitSeam.join p (hk j))) hq ((V).pairModules j).obj
    ((V).key_pairModules (p := p) j)

lemma null_eval {a : BoundaryColor h} (s : ClosedExpression a) (q : Contexts.nil.env ⟶ (atom a).env)
    (hq : q.underlying = termArrow s.erase) :
    (Z.inc (atom a)).obj (Z.contextAction.null q) = (D h).closedTermValue (c := a) s.erase := by
  let o := ((D h).unit LiftedAction.isEmpty_nil).inv.obj ()
  rw [Z.eval_null q o]
  simp only [hq]
  rfl

lemma act_unit {p : d.Node} (x : ClosedExpression (s (.arrow p p)))
    (hq : r.functor.map (SplitSeam.entry p).underlying = termArrow x.erase) :
    (H.hull (R.C (s (.arrow p p)).site)).category.Isomorphic
      ((e.inIntervalColor Z r p p).obj ((T).unit p))
      ((H.hull (R.C (s (.arrow p p)).site)).includeObj x.wire) :=
  e.toHull_mark Z (T).relabeling ((T).unit p) x
    (null_eval Z x (r.activeFunctor.map (SplitSeam.entry p)) hq)

end

end OAI.Geometry.Skein.Collar.HullComparison

namespace OAI.Geometry.Skein.Collar.HullComparison.Dim

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass EnhancedSewing

private lemma ff_trot {S T : CategoryTheory.BigradedDG.Morita.BundledCategory} {a b : S ⥤ₕ T}
    (e : a.quasiFunctorClass = b.quasiFunctorClass) (h : a.underlying.FullyFaithful) :
    b.underlying.FullyFaithful := by
  rw [QuasiFunctor.quasiFunctorClass, QuasiFunctor.quasiFunctorClass, marked_eq] at e
  exact e.choose_spec.qff h

private lemma like_aux {S T U V : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (a : S ⥤ₕ T) (b : T ⥤ₕ V) (c : S ⥤ₕ U) (d : U ⥤ₕ V)
    (e : a.quasiFunctorClass ≫ᵀ b.quasiFunctorClass = c.quasiFunctorClass ≫ᵀ d.quasiFunctorClass)
    (hb : b.underlying.FullyFaithful) (x : S) (y : T) :
    T.Isomorphic (a.obj x) y ↔ V.Isomorphic (d.obj (c.obj x)) (b.obj y) := by
  rw [← after_quasiFunctorClass, ← after_quasiFunctorClass] at e
  have p := (cohomologyNatIso e).isomorphic x
  exact ⟨fun q => p.symm.trans (q.map _), fun q => Isomorphic.lift hb (p.trans q)⟩

private lemma ff_aux {S T U V : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (a : S ⥤ₕ T) (b : T ⥤ₕ V) (c : S ⥤ₕ U) (d : U ⥤ₕ V)
    (e : a.quasiFunctorClass ≫ᵀ b.quasiFunctorClass = c.quasiFunctorClass ≫ᵀ d.quasiFunctorClass)
    (hb : b.underlying.FullyFaithful) (hc : c.underlying.FullyFaithful)
      (hd : d.underlying.FullyFaithful) :
    a.underlying.FullyFaithful := by
  have h : (b.after a).underlying.FullyFaithful := by
    rw [← after_quasiFunctorClass, ← after_quasiFunctorClass] at e
    exact ff_trot e.symm (hc.compose hd)
  intro x y
  have t : Function.Bijective ((b.after a).mapCohomology (x := x) (y := y)) := h _ _
  rw [funext (b.after_h _)] at t
  exact (Function.Bijective.of_comp_iff' (hb _ _) _).mp t

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
variable {e : HullComparison D F P}
variable {k : D .lifted ⟶ onPullback (forget .lifted) (D .bare)} (dim : e.Dim k)
include dim

lemma fullyFaithful {a : BoundaryColor .lifted}
    (h : (F.action.forgetPhase (TangleOperad.Color.ofBoundary a.site)).underlying.FullyFaithful) :
    FullyFaithful (k.app ctx⟦a⟧) :=
  (DGCat.qff_iff_quasiFunctor _).mpr (ff_aux (inducedFunctor (k.app ctx⟦a⟧)) (e.read a.forget)
      (e.read a)
    (F.action.forgetPhase (TangleOperad.Color.ofBoundary a.site)) (dim a) (e.fullyFaithful _) (e.fullyFaithful _) h)

private lemma tied (a : BoundaryColor .lifted)
    (x : ((D .lifted).obj ctx⟦a⟧).Obj) (y : ((D .bare).obj ctx⟦a.forget⟧).Obj) :
    ((D .bare).obj ctx⟦a.forget⟧).bundled.Isomorphic ((k.app ctx⟦a⟧).obj x) y ↔
      (H.hull (R.C a.forget.site)).category.Isomorphic
        ((F.action.forgetPhase (TangleOperad.Color.ofBoundary a.site)).obj ((e.read a).obj x))
          ((e.read a.forget).obj y) :=
  like_aux (inducedFunctor (k.app ctx⟦a⟧)) (e.read a.forget) (e.read a)
    (F.action.forgetPhase (TangleOperad.Color.ofBoundary a.site)) (dim a) (e.fullyFaithful _) x y

/-- Erase comparison. -/
lemma crossing (Z : LiftedAction (D .lifted)) (V : LiftedAction (D .bare))
    {d : SplitSeam.{0}} {s : d.Slot → BoundaryColor .lifted} (r : SubstitutionMap s)
    (i : d.Node) (j : d.East)
    (ha : (F.action.forgetPhase (TangleOperad.Color.ofBoundary
            (s (.arrow i i)).site)).underlying.FullyFaithful)
    (he : (F.action.forgetPhase (TangleOperad.Color.ofBoundary
            (s (.east j i)).site)).underlying.FullyFaithful)
    (broad : CategoryTheory.BigradedDG.OperadicCorrespondence.PreservesCuts (D .bare)) :
    ∃ c : ModuleComparison (Z.contextAction.leftAction r j) (V.contextAction.leftAction
        (r.follow (forget .lifted)) j) i i,
      (∀ x y, Nonempty (c.A.Matching x y) ↔
          (H.hull (R.C (s (.arrow i i)).forget.site)).category.Isomorphic
        ((F.action.forgetPhase (TangleOperad.Color.ofBoundary (s (.arrow i i)).site)).obj
            ((e.inIntervalColor Z r i i).obj x))
        ((e.inIntervalColor V (r.follow (forget .lifted)) i i).obj y)) ∧
      (∀ x y, Nonempty (c.E.Matching x y) ↔
          (H.hull (R.C (s (.east j i)).forget.site)).category.Isomorphic
        ((F.action.forgetPhase (TangleOperad.Color.ofBoundary (s (.east j i)).site)).obj
            ((e.inEast Z r j i).obj x))
        ((e.inEast V (r.follow (forget .lifted)) j i).obj y)) := by
  refine ⟨compareModules Z V r (forget .lifted) i j k (dim.fullyFaithful ha)
      (dim.fullyFaithful he) broad, ?_, ?_⟩
  · intro x y
    unfold Correspondence.Matching
    rw [compareModules_left, compareModules_right]
    exact dim.tied (s (.arrow i i)) ((Z.homMap r i i).obj x)
      ((V.homMap (r.follow (forget .lifted)) i i).obj y)
  · intro x y
    unfold Correspondence.Matching
    rw [compareModules_east_l, compareModules_east_r]
    exact dim.tied (s (.east j i)) ((Z.eastMark r i j).obj x)
      ((V.eastMark (r.follow (forget .lifted)) i j).obj y)

end

end OAI.Geometry.Skein.Collar.HullComparison.Dim
