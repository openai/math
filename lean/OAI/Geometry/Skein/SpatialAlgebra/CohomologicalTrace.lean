import OAI.CategoryTheory.DG.Displayed
import OAI.Geometry.Skein.SpatialAlgebra.LocalDiagrams
import OAI.Geometry.Skein.SpatialAlgebra.PrismModel

/-!
A trace identifies the cohomology at each color with the prescribed model. Trace conditions
invariant under weak equivalence restrict to decorated systems.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat
universe u v
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L R : Manifold.Collars.CollaredPiece 2}
variable {P Q : Topology.Prism}

variable {U : Signatures h} {T : Decorations U} {a b : Color T P}
variable {A : CylinderAlgebra h}

structure PointComparison (o : PrismExtension A) (X : EnhancedFamily T) where
  homologyFunctor {P : Topology.Prism} (a : Color T P) :
    HomologyFunctor (X.dg a).asBimoduleObject (o.mat a.out) ObjectFamily.out
  iso {P : Topology.Prism} (a : Color T P) : IsIso (homologyFunctor a).hom

variable {o : PrismExtension A} {X Y Z : EnhancedFamily T}

namespace PointComparison

def link (E : PointComparison o X) (a : Color T P) :
    (X.dg a).asBimoduleObject ⟶ o.mat a.out :=
  (E.homologyFunctor a).hom

instance (E : PointComparison o X) (a : Color T P) : IsIso (E.link a) := E.iso a

lemma ext {E D : PointComparison o X}
    (e : ∀ {P : Topology.Prism} (a : Color T P), E.link a = D.link a) :
    E = D := by
  cases E; cases D; congr; funext P a; exact HomologyFunctor.ext (e a)

def evaluateAt (E : PointComparison o X) (a : Color T P) (p : P) :
    (X.dg a).asBimoduleObject ⟶ CylinderAlgebraAction.fiber A (a.signature p) :=
  E.link a ≫ o.eval _ p

lemma evaluateAt_obj (E : PointComparison o X) (a : Color T P) (p : P) (n : ObjectFamily a) :
    (E.evaluateAt a p).obj n = n.get p := rfl

lemma dk (E : PointComparison o X) (a : Color T P) (p : P) :
    CohomologyCat.DKEquivalence (E.evaluateAt a p) :=
  (CohomologyCat.dk_of_iso _).comp (o.dk _ p)

instance (E : PointComparison o X) (a : Color T Topology.Prism.unit) (p : Topology.Prism.unit) :
    IsIso (E.evaluateAt a p) := by
  let := o.iso a.out p
  unfold evaluateAt; infer_instance

variable (f : ∀ {P : Topology.Prism} (a : Color T P), (X.dg a).asBimoduleObject ⟶ o.mat a.out)
  (obj : ∀ {P : Topology.Prism} (a : Color T P) (n : ObjectFamily a), (f a).obj n = n.out)
  (i : ∀ {P : Topology.Prism} (a : Color T P), IsIso (f a))

def of : PointComparison o X where
  homologyFunctor a := HomologyFunctor.over (f a) ObjectFamily.out (obj a)
  iso a := by rw [HomologyFunctor.over_hom]; exact i a

lemma link_of (a : Color T P) : (of f obj i).link a = f a :=
  HomologyFunctor.over_hom _ _ (obj a)

end PointComparison

structure Trace (o : PrismExtension A) (X : EnhancedFamily T) extends PointComparison o X where
  pull {P Q : Topology.Prism} (a : Color T P) (r : Q ⟶ P) :
    (X.pull a r).cohomology ≫ toPointComparison.link (a.pull r) = toPointComparison.link a ≫ o.pull a.out r

namespace Trace
attribute [reassoc] pull

lemma ext {E D : Trace o X}
    (e : ∀ {P : Topology.Prism} (a : Color T P), E.link a = D.link a) :
    E = D := by
  cases E; cases D; congr; exact PointComparison.ext e

@[reassoc] lemma pull_evaluateAt (E : Trace o X) (a : Color T P) (r : Q ⟶ P) (q : Q) :
    (X.pull a r).cohomology ≫ E.evaluateAt (a.pull r) q = E.evaluateAt a (r q) := by
  unfold PointComparison.evaluateAt; erw [E.pull_assoc a r, o.eval_pull a.out r q]

lemma dk_pull (E : Trace o X) (a : Color T P) (r : Q ⟶ P) :
    MarkedDG.DKEquivalence (X.pull a r) := by
  apply (MarkedDG.cohomology_dk_iff _).mp
  apply (CohomologyCat.dk_of_iso (E.link (a.pull r))).of_comp_left
  erw [E.pull]
  exact (CohomologyCat.dk_of_iso _).comp (o.dk_pull ..)

structure PreservedBy (E : Trace o X) (D : Trace o Y) (f : X ⟶ Y) : Prop where
  sq {P : Topology.Prism} (a : Color T P) : (f.app a).cohomology ≫ D.link a = E.link a

namespace PreservedBy
attribute [reassoc] sq

lemma id (E : Trace o X) : E.PreservedBy E (𝟙 X) :=
  ⟨fun _ => by erw [EnhancedFamily.id_app, MarkedDG.id_cohomology, id_comp]⟩

variable {E : Trace o X} {D : Trace o Y} {C : Trace o Z} {f : X ⟶ Y}

lemma comp {g : Y ⟶ Z} (h : E.PreservedBy D f) (k : D.PreservedBy C g) :
    E.PreservedBy C (f ≫ g) :=
  ⟨fun _ => by erw [EnhancedFamily.comp_app, MarkedDG.comp_cohomology, assoc, k.sq, h.sq]⟩

lemma iso (h : E.PreservedBy D f) : IsIso f := by
  refine EnhancedFamily.Hom.isIso _ fun a => ?_
  have d := (MarkedDG.cohomology_dk_iff _).mp
    ((CohomologyCat.dk_of_iso (D.link a)).of_comp_left
      (show CohomologyCat.DKEquivalence ((f.app a).cohomology ≫ _) from h.sq a ▸ CohomologyCat.dk_of_iso (E.link a)))
  apply d.qff.isIso
  rw [show (f.app a).obj = _root_.id from funext (f.obj a)]
  exact Function.bijective_id

lemma inverse (h : E.PreservedBy D f) [IsIso f] : D.PreservedBy E (inv f) :=
  ⟨fun a => by
    erw [← h.sq a, ← assoc, ← MarkedDG.comp_cohomology, ← EnhancedFamily.comp_app,
      IsIso.inv_hom_id, EnhancedFamily.id_app, MarkedDG.id_cohomology, id_comp]⟩

lemma below (h : E.PreservedBy D f) {E' : Trace o X} (h' : E'.PreservedBy D f) :
    E = E' :=
  ext fun a => (h.sq a).symm.trans (h'.sq a)

lemma above (h : E.PreservedBy D f) {D' : Trace o Y} (h' : E.PreservedBy D' f) :
    D = D' := by let := h.iso; exact h.inverse.below h'.inverse

end PreservedBy

variable (f : X ⟶ Y) [IsIso f]

private def downLine (D : Trace o Y) : PointComparison o X :=
  PointComparison.of (fun a => (f.app a).cohomology ≫ D.link a)
    (fun a n => congrArg (D.link a).obj (f.obj a n))
    (fun a => by
      change IsIso (MarkedDG.cohomology.map (f.app a) ≫ D.link a)
      infer_instance)

private lemma downLine_link (D : Trace o Y) (a : Color T P) :
    (downLine f D).link a = (f.app a).cohomology ≫ D.link a :=
  HomologyFunctor.over_hom ((f.app a).cohomology ≫ D.link a) ObjectFamily.out
    (fun n => congrArg (D.link a).obj (f.obj a n))

def lower (D : Trace o Y) : Trace o X where
  toPointComparison := downLine f D
  pull a r := by
    erw [downLine_link, downLine_link, ← assoc, ← MarkedDG.comp_cohomology, f.natural,
      MarkedDG.comp_cohomology, assoc, D.pull, assoc]

lemma lower_over (D : Trace o Y) : (D.lower f).PreservedBy D f :=
  ⟨fun _ => (downLine_link ..).symm⟩

def raise (E : Trace o X) : Trace o Y :=
  lower (inv f) E

lemma raise_over (E : Trace o X) : E.PreservedBy (E.raise f) f := by
  simpa only [raise, IsIso.inv_inv] using (lower_over (inv f) E).inverse

end Trace

namespace Trace

structure FiberIso (o : PrismExtension A) (X : EnhancedFamily T) where
  image {P : Topology.Prism} (a : Color T P) : (X.dg a).asBimoduleObject ⟶ o.mat a.out
  obj {P : Topology.Prism} (a : Color T P) (n : ObjectFamily a) : (image a).obj n = n.out
  iso {P : Topology.Prism} (a : Color T P) : IsIso (image a)
  pull {P Q : Topology.Prism} (a : Color T P) (r : Q ⟶ P) :
    (X.pull a r).cohomology ≫ image (a.pull r) = image a ≫ o.pull a.out r

variable (p : FiberIso o X)

private def patternLine : PointComparison o X :=
  PointComparison.of p.image p.obj p.iso

private lemma patternLine_eq (a : Color T P) :
    (patternLine p).link a = p.image a :=
  PointComparison.link_of p.image p.obj p.iso a

def FiberIso.etch : Trace o X where
  toPointComparison := patternLine p
  pull _ _ := by erw [patternLine_eq,patternLine_eq,p.pull]

lemma FiberIso.link (a : Color T P) : p.etch.link a = p.image a :=
  patternLine_eq ..

end Trace

variable {F G H : SpatialAlgebra.Diagram T}

@[reassoc] lemma Trace.fiber_pull (E : Trace o (enhancedFamily F)) (a : Color T P) (r : Q ⟶ P) :
    CohomologyCat.Q.map (fiberPull F a r) ≫ E.link (a.pull r) = E.link a ≫ o.pull a.out r := by
  erw [← CohomologyCat.strict_cohomology]
  exact E.pull a r

@[reassoc] lemma Trace.PreservedBy.fiber {E : Trace o (enhancedFamily F)}
    {D : Trace o (enhancedFamily G)}
    {f : F ⟶ G} (e : E.PreservedBy D ((fibers T).map f)) (a : Color T P) :
    CohomologyCat.Q.map (fiberMap f a) ≫ D.link a = E.link a := by
  erw [← CohomologyCat.strict_cohomology]
  exact e.sq a

def Trace.Accurate (E : Trace o (enhancedFamily F)) : Prop :=
  ∀ {P : Topology.Prism} {a b : Color T P} (f : SpatialAlgebra.Unary a b),
    CohomologyCat.Q.map (fiberUnary F f) ≫ E.link b = E.link a ≫ o.unary f.out

lemma Trace.PreservedBy.iso_fiber {E : Trace o (enhancedFamily F)} {D : Trace o (enhancedFamily G)}
    {f : F ⟶ G} (e : E.PreservedBy D ((fibers T).map f)) (a : Color T P) :
    IsIso (CohomologyCat.Q.map (fiberMap f a)) := by
  have := e.fiber a
  erw [← IsIso.eq_comp_inv] at this
  rw [this]; infer_instance

lemma Trace.PreservedBy.accurate {E : Trace o (enhancedFamily F)} {D : Trace o (enhancedFamily G)}
    {f : F ⟶ G} (e : E.PreservedBy D ((fibers T).map f)) :
    E.Accurate ↔ D.Accurate := by
  apply forall_congr' fun _ => forall_congr' fun a => forall_congr' fun b => forall_congr'
    fun g => ?_
  let := e.iso_fiber a
  erw [← e.fiber b, ← e.fiber a, ← Functor.map_comp_assoc, fiberMap_unary,
    Functor.map_comp_assoc, assoc, cancel_epi]

structure History (o : PrismExtension A) (F : SpatialAlgebra.Diagram T) extends Trace o
    (enhancedFamily F) where
  accurate : toTrace.Accurate

namespace History

lemma ext {E D : History o F} (e : E.toTrace = D.toTrace) : E = D := by
  cases E; cases D; congr

@[reassoc] lemma unary (E : History o F) (f : SpatialAlgebra.Unary a b) :
    CohomologyCat.Q.map (fiberUnary F f) ≫ E.link b = E.link a ≫ o.unary f.out :=
  E.accurate f

@[reassoc] lemma unary_evaluateAt (E : History o F) (f : SpatialAlgebra.Unary a b) (p : P) :
    CohomologyCat.Q.map (fiberUnary F f) ≫ E.evaluateAt b p = E.evaluateAt a p ≫
      CylinderAlgebraAction.unary A (f.op p) := by
  unfold PointComparison.evaluateAt; erw [E.unary_assoc, o.eval_unary, assoc]; rfl

structure PreservedBy (E : History o F) (D : History o G) (f : F ⟶ G) : Prop where
  fiber {P : Topology.Prism} (a : Color T P) : CohomologyCat.Q.map (fiberMap f a) ≫ D.link a = E.link a

namespace PreservedBy
attribute [reassoc] PreservedBy.fiber

variable {E : History o F} {D : History o G} {C : History o H} {f : F ⟶ G}

lemma iff_over : E.PreservedBy D f ↔ E.toTrace.PreservedBy D.toTrace ((fibers T).map f) := by
  refine ⟨fun e => ⟨fun a => ?_⟩, fun e => ⟨e.fiber⟩⟩
  erw [← e.fiber, ← CohomologyCat.strict_cohomology]; rfl

lemma «over» (e : E.PreservedBy D f) : E.toTrace.PreservedBy D.toTrace ((fibers T).map f) :=
  iff_over.mp e

lemma id (E : History o F) : E.PreservedBy E (𝟙 F) :=
  iff_over.mpr (by erw [(fibers T).map_id]; exact Trace.PreservedBy.id _)

lemma comp {g : G ⟶ H} (h : E.PreservedBy D f) (k : D.PreservedBy C g) :
    E.PreservedBy C (f ≫ g) :=
  iff_over.mpr (by erw [Functor.map_comp]; exact h.over.comp k.over)

lemma below (h : E.PreservedBy D f) {E' : History o F} (h' : E'.PreservedBy D f) :
    E = E' :=
  ext (h.over.below h'.over)

lemma above (h : E.PreservedBy D f) {D' : History o G} (h' : E.PreservedBy D' f) :
    D = D' :=
  ext (h.over.above h'.over)

end PreservedBy

variable {f : F ⟶ G} (w : WeakEq f)

def lower (D : History o G) : History o F :=
  letI := iso_fibers w
  ⟨D.toTrace.lower ((fibers T).map f),
    (Trace.lower_over ..).accurate.mpr D.accurate⟩

lemma lower_kept (D : History o G) : (D.lower w).PreservedBy D f :=
  letI := iso_fibers w
  PreservedBy.iff_over.mpr (Trace.lower_over ..)

def raise (E : History o F) : History o G :=
  letI := iso_fibers w
  ⟨E.toTrace.raise ((fibers T).map f),
    (Trace.raise_over ..).accurate.mp E.accurate⟩

lemma raise_kept (E : History o F) : E.PreservedBy (E.raise w) f :=
  letI := iso_fibers w
  PreservedBy.iff_over.mpr (Trace.raise_over ..)

end History

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat
universe u v
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L R : Manifold.Collars.CollaredPiece 2}
variable {P Q : Topology.Prism}

variable {U : Signatures h} {T T' T'' : Decorations U} {a b : Color T P}
variable {A : CylinderAlgebra h} {o : PrismExtension A}

/-- `IsLocal` shows with weak equivalences. -/
abbrev LocalDiagrams (T : Decorations U) := FullSubcat (IsLocal (T := T))

structure TraceCondition (o : PrismExtension A) (T : Decorations U) where
  allow {F : SpatialAlgebra.Diagram T} : IsLocal F → History o F → Prop
  invariant {F G : SpatialAlgebra.Diagram T} {s : IsLocal F} {t : IsLocal G} {E : History o F} {D : History o G}
    {f : F ⟶ G} : WeakEq f → E.PreservedBy D f → (allow s E ↔ allow t D)

namespace TraceCondition

structure AdmissibleHistory (c : TraceCondition o T) (x : LocalDiagrams T) where
  history : History o x.val
  proof : c.allow x.prop history

variable {c : TraceCondition o T} {x y z : LocalDiagrams T}

lemma AdmissibleHistory.ext {a b : c.AdmissibleHistory x} (e : a.history = b.history) : a = b := by
  cases a; cases b; congr

variable (c)

def series : Displayed (LocalDiagrams T) where
  Obj := c.AdmissibleHistory
  Hom f p q := PLift (p.history.PreservedBy q.history f.val)
  id' p e := by subst_vars; exact ⟨History.PreservedBy.id _⟩
  comp' a b e := by subst_vars; exact ⟨a.down.comp b.down⟩
  id_comp' _ _ := Subsingleton.elim ..
  comp_id' _ _ := Subsingleton.elim ..
  assoc' _ _ _ _ _ _ _ := Subsingleton.elim ..

/-- Solution category. -/
abbrev Solutions := c.series.Total

instance (f : x ⟶ y) (p : c.series.Obj x) (q : c.series.Obj y) :
    Subsingleton (c.series.Hom f p q) := inferInstanceAs (Subsingleton (PLift _))

variable {c}

def send (f : x ⟶ y) (p : c.AdmissibleHistory x) : c.AdmissibleHistory y :=
  ⟨p.history.raise f.prop, (c.invariant f.prop (History.raise_kept f.prop _)).mp p.proof⟩

def pullHistory (f : x ⟶ y) (q : c.AdmissibleHistory y) : c.AdmissibleHistory x :=
  ⟨q.history.lower f.prop, (c.invariant f.prop (History.lower_kept f.prop _)).mpr q.proof⟩

def sends (f : x ⟶ y) (p : c.AdmissibleHistory x) : c.series.Hom f p (send f p) :=
  ⟨History.raise_kept f.prop _⟩

def pullArrow (f : x ⟶ y) (q : c.AdmissibleHistory y) : c.series.Hom f (pullHistory f q) q :=
  ⟨History.lower_kept f.prop _⟩

lemma above {f : x ⟶ y} {p : c.AdmissibleHistory x} {q q' : c.AdmissibleHistory y}
    (a : c.series.Hom f p q) (b : c.series.Hom f p q') : q = q' :=
  AdmissibleHistory.ext (a.down.above b.down)

lemma below {f : x ⟶ y} {p p' : c.AdmissibleHistory x} {q : c.AdmissibleHistory y}
    (a : c.series.Hom f p q) (b : c.series.Hom f p' q) : p = p' :=
  AdmissibleHistory.ext (a.down.below b.down)

lemma flat (c : TraceCondition o T) : c.series.GroupoidalBifibration where
  src f p := ⟨_, ⟨sends f p⟩⟩
  tgt f q := ⟨_, ⟨pullArrow f q⟩⟩
  pre {_ _ _ _ g _ _ q _} a e := by
    refine ⟨Function.injective_of_subsingleton _, fun b => ?_⟩
    cases above (c.series.comp' a (sends g q) e) b
    exact ⟨sends g q, Subsingleton.elim ..⟩
  post {_ _ _ f _ _ _ q _} b e := by
    refine ⟨Function.injective_of_subsingleton _, fun a => ?_⟩
    cases below (c.series.comp' (pullArrow f q) b e) a
    exact ⟨pullArrow f q, Subsingleton.elim ..⟩

end TraceCondition

namespace DecorationMap

variable (r : DecorationMap T T') {F G : SpatialAlgebra.Diagram T'}

def pullComparison (E : Trace o (enhancedFamily F)) :
    PointComparison o (enhancedFamily (r.restrictDiagram.obj F)) where
  homologyFunctor a := HomologyFunctor.of (CohomologyCat.Q.map (r.fiberMap F a) ≫ E.link (r.color a))
  iso a := inferInstanceAs (IsIso (CohomologyCat.Q.map (r.fiberMap F a) ≫ E.link (r.color a)))

def pullTrace (E : Trace o (enhancedFamily F)) :
    Trace o (enhancedFamily (r.restrictDiagram.obj F)) where
  toPointComparison := pullComparison r E
  pull a p := by
    change (MarkedDG.strict (fiberPull _ a p)).cohomology ≫
      CohomologyCat.Q.map (r.fiberMap F (a.pull p)) ≫ E.link _ = (CohomologyCat.Q.map (r.fiberMap F a) ≫ E.link _) ≫ _
    erw [CohomologyCat.strict_cohomology, ← Functor.map_comp_assoc, DecorationMap.fiberMap_pull,
        Functor.map_comp_assoc,
      E.fiber_pull (r.color a) p, assoc]; rfl

lemma pullTrace_link (E : Trace o (enhancedFamily F)) (a : Color T P) :
    (r.pullTrace E).link a = CohomologyCat.Q.map (r.fiberMap F a) ≫ E.link (r.color a) := rfl

private def liftTracePattern (E : Trace o (enhancedFamily (r.restrictDiagram.obj F))) :
    Trace.FiberIso o (enhancedFamily F) where
  image a := inv (CohomologyCat.Q.map (r.fiberMap F (r.color.symm a))) ≫ E.link (r.color.symm a)
  obj a n := by
    have e := congrArg (fun f => f.obj n)
      (IsIso.inv_hom_id (CohomologyCat.Q.map (r.fiberMap F (r.color.symm a))))
    exact congrArg ObjectFamily.out e
  iso a := by infer_instance
  pull a p := by
    change (MarkedDG.strict (fiberPull F a p)).cohomology ≫ _ = _
    erw [CohomologyCat.strict_cohomology, assoc, ← E.fiber_pull (r.color.symm a) p,
      ← cancel_epi (CohomologyCat.Q.map (r.fiberMap F (r.color.symm a))), IsIso.hom_inv_id_assoc,
      ← Functor.map_comp_assoc, ← r.fiberMap_pull F (r.color.symm a) p,
      Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]
    rfl

lemma injective_pullTrace : Function.Injective (r.pullTrace (o := o) (F := F)) := by
  intro E D e
  refine Trace.ext (fun a => ?_)
  obtain ⟨a, rfl⟩ := r.color.surjective a
  erw [← cancel_epi (CohomologyCat.Q.map (r.fiberMap F a)), ← pullTrace_link r E,
    ← pullTrace_link r D, e]

lemma surjective_pullTrace : Function.Surjective (r.pullTrace (o := o) (F := F)) := by
  intro E
  refine ⟨(liftTracePattern r E).etch, Trace.ext fun a => ?_⟩
  erw [pullTrace_link, Trace.FiberIso.link]
  exact IsIso.hom_inv_id_assoc (CohomologyCat.Q.map (r.fiberMap F a)) (E.link a)

lemma pullTrace_seq (s : DecorationMap T' T'') {Z : SpatialAlgebra.Diagram T''}
    (E : Trace o (enhancedFamily Z)) :
    (r.seq s).pullTrace E = r.pullTrace (s.pullTrace E) := by
  refine Trace.ext (fun a => ?_)
  let e := E.link ((r.seq s).color a)
  exact (congrArg (fun f => CohomologyCat.Q.map f ≫ e) (r.fiberMap_seq s Z a)).trans
    (Functor.map_comp_assoc CohomologyCat.Q (r.fiberMap (s.restrictDiagram.obj Z) a) (s.fiberMap Z (r.color a)) e)

lemma pullTrace_accurate (E : Trace o (enhancedFamily F)) :
    (r.pullTrace E).Accurate ↔
      ∀ {P : Topology.Prism} {a b : Color T P} (f : SpatialAlgebra.Unary a b),
        CohomologyCat.Q.map (fiberUnary F (r.unary f)) ≫ E.link (r.color b) =
          E.link (r.color a) ≫ o.unary (r.unary f).out := by
  apply forall_congr' fun P => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun f => ?_
  let p := CohomologyCat.Q.map (r.fiberMap F a)
  let b' := E.link (r.color b)
  let a' := E.link (r.color a)
  have l :=
    ((Functor.map_comp_assoc CohomologyCat.Q (fiberUnary _ f) (r.fiberMap F b) b').symm.trans
    (congrArg (fun g => CohomologyCat.Q.map g ≫ b') (r.fiberMap_unary F f))).trans
    (Functor.map_comp_assoc CohomologyCat.Q (r.fiberMap F a) (fiberUnary F (r.unary f)) b')
  have u := assoc p a' (o.unary f.out)
  exact (iff_of_eq (congrArg₂ Eq l u)).trans (cancel_epi p)

def history (E : History o F) : History o (r.restrictDiagram.obj F) :=
  ⟨r.pullTrace E.toTrace, (r.pullTrace_accurate _).mpr fun f => E.unary (r.unary f)⟩

lemma history_injective :
    Function.Injective (r.history (o := o) (F := F)) :=
  fun _ _ e => History.ext (r.injective_pullTrace (congrArg History.toTrace e))

lemma history_seq (s : DecorationMap T' T'') {Z : SpatialAlgebra.Diagram T''} (E : History o Z) :
    (r.seq s).history E = r.history (s.history E) :=
  History.ext (r.pullTrace_seq ..)

lemma kept_iff (E : History o F) (D : History o G) (f : F ⟶ G) :
    (r.history E).PreservedBy (r.history D) (r.restrictDiagram.map f) ↔ E.PreservedBy D f := by
  have sq {P : Topology.Prism} (a : Color T P) :
      CohomologyCat.Q.map (SpatialAlgebra.fiberMap (r.restrictDiagram.map f) a) ≫ (r.history D).link a = (r.history E).link a ↔
        CohomologyCat.Q.map (SpatialAlgebra.fiberMap f (r.color a)) ≫ D.link (r.color a) = E.link (r.color a) := by
    let p := CohomologyCat.Q.map (r.fiberMap F a)
    let b := D.link (r.color a)
    have l := ((Functor.map_comp_assoc CohomologyCat.Q
      (SpatialAlgebra.fiberMap (r.restrictDiagram.map f) a) (r.fiberMap G a) b).symm.trans
      (congrArg (fun g => CohomologyCat.Q.map g ≫ b) (r.fiberMap_map f a))).trans
      (Functor.map_comp_assoc CohomologyCat.Q (r.fiberMap F a) (SpatialAlgebra.fiberMap f (r.color a)) b)
    exact (iff_of_eq (congrArg₂ Eq l (Eq.refl (p ≫ E.link (r.color a))))).trans (cancel_epi p)
  constructor
  · intro h
    exact ⟨fun a => (sq (r.color.symm a)).mp (h.fiber _)⟩
  · intro h
    exact ⟨fun a => (sq a).mpr (h.fiber _)⟩

def traceCondition (c : TraceCondition o T) : TraceCondition o T' where
  allow s E := c.allow (r.isLocal_restrictDiagram _ s) (r.history E)
  invariant w e := c.invariant (r.derives_restrictDiagram w) ((r.kept_iff ..).mpr e)

end DecorationMap

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

private lemma segal_detect {I J : Type} [SmallCategory I] [SmallCategory J]
    [HasProjections I] [HasProjections J] {u : I ⥤ J} (t : PreservesSlots u)
      (s : Function.Surjective u.obj)
    {F : SplitDiagram J DGCat} (h : (t.pullObj F).Segal) : F.Segal := by
  intro x a b p q c
  obtain ⟨x, rfl⟩ := s x
  obtain ⟨P, e⟩ := ProjectionFrom.exists_live ((t.equivalence x) ⁻¹' live p)
  obtain ⟨Q, f⟩ := ProjectionFrom.exists_live ((t.equivalence x) ⁻¹' live q)
  have d : Cuts P.map Q.map := ⟨P.good, Q.good, by rw [e, f, c.compl]; rfl⟩
  have l : live (u.map P.map) = live p := by
    ext s
    obtain ⟨s, rfl⟩ := (t.equivalence x).surjective s
    rw [t.mem_live_map, e]
    rfl
  have r : live (u.map Q.map) = live q := by
    rw [(t.cuts d).compl, l, c.compl]
  obtain ⟨rfl, e⟩ := HasProjections.proj_unique (t.projects P.good) c.fst l
  obtain ⟨rfl, f⟩ := HasProjections.proj_unique (t.projects Q.good) c.snd r
  simp only [eqToHom_refl, comp_id] at e f
  subst p q
  exact h d

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

lemma isLocal_detect (d : DecorationMap R T) {F : SpatialAlgebra.Diagram T}
    (s : IsLocal (d.restrictDiagram.obj F)) :
    IsLocal F where
  segal := segal_detect d.tight d.obj_bij.surjective s.segal
  prismLocal y := by
    obtain ⟨x, rfl⟩ := d.obj_bij.surjective y
    intro P r
    have h := s.prismLocal x r
    change DGCat.DKEquivalence (F.map (d.tight.active (x.active_step r))) at h
    simpa only [d.step] using h
  labelsEssSurj y := by
    obtain ⟨x, rfl⟩ := d.obj_bij.surjective y
    intro a
    obtain ⟨n, e⟩ := s.labelsEssSurj x a
    exact ⟨d.objectTuple n, d.mark_restrictDiagram F n ▸ e⟩

def restrict (d : DecorationMap R T) : LocalDiagrams T ⥤ LocalDiagrams R :=
  FullSubcat.map d.restrictDiagram d.derives_restrictDiagram d.isLocal_restrictDiagram

def changeIndex (T : Decorations U) (i : Index R) : Index T :=
  ⟨i.base, ⟨i.fiber.1, fun s =>
    let c := i.fiber.color s
    ⟨c.i, c.signature, c.allowed, c.pp⟩⟩⟩

open MonoidalCategory in
structure IsOverMap (d : DecorationMap R T) (x : LocalDiagrams R) (y : LocalDiagrams T)
    (app : ∀ i, x.val.obj i ⟶ y.val.obj (changeIndex T i)) : Prop where
  natural {i j : Index R} {f : i ⟶ j} (hf : Active f) :
    x.val.map hf ≫ app j = app i ≫ y.val.map (d.tight.active hf)
  unit {e : Index R} (he : IsEmpty (Slot e)) :
    app e ≫ (y.val.unit (d.tight.blank _ he)).hom = (x.val.unit he).hom
  split {i a b : Index R} {p : i ⟶ a} {q : i ⟶ b} (c : Cuts p q) :
    app i ≫ y.val.split (d.tight.cuts c) =
      x.val.split c ≫ (app a ⊗ₘ app b)
  we (i) : WeakEq (app i)

structure OverMap (d : DecorationMap R T) (x : LocalDiagrams R) (y : LocalDiagrams T) where
  app : ∀ i, x.val.obj i ⟶ y.val.obj (changeIndex T i)
  ok : IsOverMap d x y app

namespace OverMap

variable {d : DecorationMap R T} {x : LocalDiagrams R} {y : LocalDiagrams T}

lemma ext {a b : OverMap d x y} (e : ∀ i, a.app i = b.app i) : a = b := by
  cases a; cases b; cases funext e; rfl

def change (a : OverMap d x y) {e : DecorationMap R T} (q : d = e) : OverMap e x y :=
  ⟨a.app, q ▸ a.ok⟩

def unwrap (a : OverMap d x y) : x ⟶ (restrict d).obj y :=
  ⟨⟨a.app, a.ok.natural, a.ok.unit, a.ok.split⟩, a.ok.we⟩

def cartesianLift (d : DecorationMap R T) (y : LocalDiagrams T) :
    OverMap d ((restrict d).obj y) y :=
  let a := 𝟙 ((restrict d).obj y)
  ⟨fun _ => 𝟙 _, a.val.natural, a.val.unit, a.val.split, a.prop⟩

def vertical {w : LocalDiagrams R} (a : x ⟶ w) : OverMap (DecorationMap.id R) x w :=
  ⟨a.val.app, a.val.natural, a.val.unit, a.val.split, a.prop⟩

def under {w : LocalDiagrams R} (a : OverMap (DecorationMap.id R) x w) : x ⟶ w :=
  ⟨⟨a.app, a.ok.natural, a.ok.unit, a.ok.split⟩, a.ok.we⟩

variable {S : Decorations U} {e : DecorationMap T S} {z : LocalDiagrams S}

def seq (a : OverMap d x y) (b : OverMap e y z) : OverMap (d.seq e) x z :=
  let c := a.unwrap ≫ (restrict d).map b.unwrap
  ⟨fun i => a.app i ≫ b.app _, c.val.natural, c.val.unit, c.val.split, c.prop⟩

/-- Transition comparing restrictions of a fixed target. -/
def cross (d : DecorationMap R T) (e : DecorationMap T S) (z : LocalDiagrams S) :
    OverMap d ((restrict (d.seq e)).obj z) ((restrict e).obj z) :=
  let a := 𝟙 ((restrict (d.seq e)).obj z)
  ⟨fun _ => 𝟙 _, a.val.natural, a.val.unit, a.val.split, a.prop⟩

def restrictMap (d : DecorationMap R T) (a : OverMap e y z) :
    (restrict d).obj y ⟶ (restrict (d.seq e)).obj z :=
  let b := (restrict d).map a.unwrap
  ⟨⟨fun i => a.app (changeIndex T i), b.val.natural, b.val.unit, b.val.split⟩,
      fun i => a.ok.we (changeIndex T i)⟩

end OverMap

end

end OAI.Geometry.Skein.DecorationDescent
