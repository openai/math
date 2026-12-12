import OAI.Geometry.Skein.CouponArray.DecorationAction
import OAI.Geometry.Skein.CouponArray.LocalEquivalences
import OAI.Geometry.Skein.CouponArray.TracedAlgebras
import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects

/-!
Testing the action on bars detects whether a comparison respects the trace of all rectangular
operations.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category SpatialAlgebra OAI.CategoryTheory.DG MarkedArrays

variable {v : ArrayAction} {C : UnaryTest (Rectangles .plain)} {P : Topology.Prism}

def StableUnderBars (v : ArrayAction) (C : UnaryTest (Rectangles .plain)) : Prop :=
  ∀ {P' a b} {f : BarFamily P' a b} {x y} (e : v.Acts f x y) (j : Cell b),
    C.OnOperations (v.induce e j)

namespace StableUnderBars

lemma cellOp (h : StableUnderBars v C) {x y : MarkedArrays v .plain} (f : x ⟶ y) (j : y.Cells) :
    C.OnOperations (f.cellOp j) := by
  change C.OnOperations (v.undecoratedOp f.actsOn j)
  unfold ArrayAction.undecoratedOp
  apply C.onOperations_shift
  exact h _ _

lemma selectedOperation (h : StableUnderBars v C) {x y : MarkedContext v .plain} (f : x ⟶ y)
    (j : y.Pos) :
    C.OnOperations (MarkedContext.operation f j) := by
  unfold MarkedContext.operation
  refine C.onOperations_sub (h.cellOp _ _) ?_
  intro i
  by_cases m : i ∈ f.domain
  · obtain ⟨k, rfl⟩ := x.selectedCell_exists (f.sub m)
    rw [x.cellTerm_selectedCell _ _ _ m, Operation.pull_var]
    exact C.onOperations_var _
  · rw [x.cellTerm_null _ _ m]
    exact fun _ _ no => no.elim

private lemma catch_var {I : Type} [Finite I] {u : I → EdgeColor P} {c : EdgeColor P}
    (z : Operation u c) (n : ∀ i, ObjectFamily (u i))
    {i : I} (m : i ∈ z.used) (h : Renaming.Var z i) :
    C.ReflectsTest (z.partialApply n m) := by
  obtain ⟨e, rfl⟩ := h
  subst c
  change C.ReflectsTest ((Operation.var u i).partialApply n m)
  rw [Operation.partialApply_var]
  exact C.catch_id _

lemma spread (h : StableUnderBars v C) (r : CouponCriterion v .plain)
    (I : FiniteIndex) (w : LayoutFamily Topology.Prism.unit (ArrayFamily.band I))
    (x : ActiveCat (MarkedContext v .plain))
    (a : (profileStructure v .plain).obj ⟨MarkedContext.band v .plain Topology.Prism.unit I w⟩ ⟶
        (profileStructure v .plain).obj x) :
    C.OnArrows a.underlying := by
  refine r.spread (fun _ _ f => C.OnArrows f.underlying) (fun _ => C.onArrows_id _) ?_ ?_ I w x a
  · intro _ _ _ b f k
    exact C.onArrows_comp k (C.onArrows_of_onOperations _
        (fun j => h.selectedOperation f.underlying j))
  · intro _ _ _ b f k
    refine C.onArrows_cancel b.underlying ((profileStructure v .plain).map f).underlying
      ((profileStructure v .plain).map f).active ?_
    intro n j i m
    have p := (MarkedContext.uses_operation f.underlying i j).mp m
    exact @catch_var C _ _ _ _ _ (MarkedContext.operation f.underlying j)
      (fun l => (n l).pull _) i m (selectedOperation_var f.underlying k.1 p.1 p.2)

lemma ok_vertex (h : StableUnderBars v C) (r : CouponCriterion v .plain)
    {a b : EdgeColor Topology.Prism.unit} (s : Unary a b) : C.OnUnary s := by
  obtain ⟨I, x, hx⟩ := MarkedContext.exists_band_singleton v a
  obtain ⟨J, y, hy⟩ := MarkedContext.exists_band_singleton v b
  apply C.onUnary_toArrow (v.available a).some
  let use (A B : RectangleIndex .plain) : Prop := ∀ (f : A ⟶ B), Active f → C.OnArrows f
  have pass : use (singleton a) (singleton b) := by
    rw [← hx, ← hy]
    intro f hf
    exact h.spread r I x ⟨MarkedContext.band _ _ _ J y⟩ ⟨f, hf⟩
  exact pass s.toArrow s.active_toArrow

lemma ok (h : StableUnderBars v C) (r : CouponCriterion v .plain)
    {a b : EdgeColor P} (s : Unary a b) : C.OnUnary s :=
  C.onUnary_pointwise s (Topology.Prism.const Topology.Prism.unit (Topology.Prism.point _))
    (h.ok_vertex r _)

end StableUnderBars

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG CylinderMovie _root_.CategoryTheory Category
  MonoidalCategory

variable {v : ArrayAction} {A : CylinderAlgebra .bare} {o : PrismExtension A}

variable {F : SpatialAlgebra.Diagram (Rectangles .plain)} {P Q R : Topology.Prism}

private def unaryAction (F : SpatialAlgebra.Diagram (Rectangles .plain)) (a : EdgeColor P)
    {b : EdgeColor Q}
    (r : Q ⟶ P) (s : Unary (a.pull r) b) :=
  fiberPull F a r ≫ fiberUnary F s

private lemma unaryAction_seq {a : EdgeColor P} {b : EdgeColor Q} {c : EdgeColor R}
    (r : Q ⟶ P) (u : R ⟶ Q)
    (s : Unary (a.pull r) b) (t : Unary (b.pull u) c) :
    unaryAction F a (u ≫ r) ((s.pull u).seq t) = unaryAction F a r s ≫ unaryAction F b u t := by
  erw [unaryAction, unaryAction, unaryAction, fiberUnary_seq, fiberPull_comp, assoc, assoc,
    fiberUnary_pull_assoc]

private def unaryTrace (o : PrismExtension A) (a : EdgeColor P) {b : EdgeColor Q}
    (r : Q ⟶ P) (s : Unary (a.pull r) b) :=
  o.pull a.out r ≫ o.unary s.out

private lemma unaryTrace_seq {a : EdgeColor P} {b : EdgeColor Q} {c : EdgeColor R}
    (r : Q ⟶ P) (u : R ⟶ Q)
    (s : Unary (a.pull r) b) (t : Unary (b.pull u) c) :
    unaryTrace o a (u ≫ r) ((s.pull u).seq t) = unaryTrace o a r s ≫ unaryTrace o b u t := by
  erw [unaryTrace, unaryTrace, unaryTrace, Unary.out_seq, o.unary_seq, o.pull_comp,
    assoc, assoc, o.unary_pull_assoc]
  rfl

def accurateTest (E : Trace o (enhancedFamily F)) : UnaryTest (Rectangles .plain) where
  passes {_ _} a {b} r s := CohomologyCat.Q.map (unaryAction F a r s) ≫ E.link b =
    E.link a ≫ unaryTrace o a r s
  step a r := by
    erw [unaryAction, unaryTrace, fiberUnary_id, Unary.out_id, o.unary_id,
      comp_id, comp_id, E.fiber_pull]
  seq hs ht := by
    erw [unaryAction_seq, unaryTrace_seq, Functor.map_comp, assoc, ht, ← assoc, hs, assoc]
  catchStep {P Q R a b r s} u h := by
    refine (o.dk_pull b.out u).qff.cancel (fun _ => rfl) ?_
    erw [unaryAction, unaryTrace, assoc, ← E.fiber_pull b u, ← Functor.map_comp_assoc,
      assoc, fiberUnary_pull, ← fiberPull_comp_assoc, assoc, assoc, o.unary_pull,
      ← o.pull_comp_assoc]
    exact h

lemma ok_accurateTest (E : Trace o (enhancedFamily F)) {a b : EdgeColor P} (s : Unary a b) :
    (accurateTest E).OnUnary s ↔
      CohomologyCat.Q.map (fiberUnary F s) ≫ E.link b = E.link a ≫ o.unary s.out := by
  change CohomologyCat.Q.map (unaryAction F a (𝟙 _) s) ≫ E.link b =
    E.link a ≫ unaryTrace o a (𝟙 _) s ↔ _
  erw [unaryAction, unaryTrace, fiberPull_id, o.pull_id, id_comp, id_comp]

abbrev castBarAction (v : ArrayAction) (s : IsLocal F) := (barActionAlgebra v).obj s.algebra

lemma cast_cellComponent (s : IsLocal F) {a b} {f : BarFamily P a b} {x y}
    (e : v.Acts f x y) (j : Cell b) (n : x.Cast)
    {i : Cell a} (p : i ∈ (v.induce e j).used) :
    (((castBarAction v s).barAction e j).specialize n (i := i)
      (by rw [(castBarAction v s).scope]; rwa [v.used] at p)).cohomology =
        CohomologyCat.Q.map (fiberUnary F ((v.induce e j).partialApply n p)) := by
  change ((s.algebra.partialAction (v.induce e j)).specialize n _).cohomology = _
  erw [← s.algebra.unary_partialApply (v.induce e j) n p, IsLocal.unary,
      CohomologyCat.strict_cohomology]

lemma cast_preservesBarTrace (s : IsLocal F) {E : Trace o (enhancedFamily F)} (d : E.Accurate) :
    PreservesBarTrace (castBarAction v s) E := by
  intro P a b f x y e j n i p
  erw [cast_cellComponent s e j n p]
  exact d _

lemma accurate_of_preservesBarTrace (r : MarkedArrays.CouponCriterion v .plain) (s : IsLocal F)
    {E : Trace o (enhancedFamily F)} (d : PreservesBarTrace (castBarAction v s) E) :
      E.Accurate := by
  have h : StableUnderBars v (accurateTest E) := by
    intro P a b f x y e j n i p
    erw [ok_accurateTest, ← cast_cellComponent s e j n p]
    exact d ..
  intro P a b g
  exact (ok_accurateTest E g).mp (h.ok r g)

def castTracedAlgebra (v : ArrayAction) (s : IsLocal F) (E : History o F) :
    TracedAlgebra v o :=
  ⟨castBarAction v s, E.toTrace, cast_preservesBarTrace s E.accurate⟩

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG CylinderMovie _root_.CategoryTheory Category
  MonoidalCategory

variable {v : ArrayAction} {A : CylinderAlgebra .bare} {o : PrismExtension A}

attribute [local instance] DGCat.relativeDK

variable {t : TestBars} {X : TracedAlgebra v o}

section
variable {F G : SpatialAlgebra.Diagram (Rectangles .plain)} {s : IsLocal F} {u : IsLocal G}

def mapAlgebra (v : ArrayAction) (s : IsLocal F) (u : IsLocal G) (f : F ⟶ G) :
    castBarAction v s ⟶ castBarAction v u :=
  (barActionAlgebra v).map (s.algebraMap u f)

lemma preservesTrace_mapAlgebra {E : History o F} {D : History o G} {f : F ⟶ G} :
    PreservesTrace (castTracedAlgebra v s E) (castTracedAlgebra v u D) (mapAlgebra v s u f) ↔
      E.PreservedBy D f :=
  History.PreservedBy.iff_over.symm

def traceCriterion (t : TestBars) (X : TracedAlgebra v o) :
    TraceCondition o (Rectangles .plain) where
  allow s E := Nonempty (TestIso t X (castTracedAlgebra v s E))
  invariant {_ _ s u _ _ _} _ k :=
    let n := ((preservesTrace_mapAlgebra (v := v) (s := s) (u := u)).mpr k).testIso t
    ⟨Nonempty.map (·.seq n), Nonempty.map (·.seq n.symm)⟩

end

variable {H : Decoration} {F G : SpatialAlgebra.Diagram (Rectangles H)} {s : IsLocal F}
  {u : IsLocal G} {P : Topology.Prism}

abbrev bareIsLocal (s : IsLocal F) := H.trivialDecoration.isLocal_restrictDiagram F s

abbrev bareBarAction (v : ArrayAction) (s : IsLocal F) := castBarAction v (bareIsLocal s)

abbrev bareTracedAlgebra (v : ArrayAction) (s : IsLocal F) (E : History o F) :=
  castTracedAlgebra v (bareIsLocal s) (H.trivialDecoration.history E)

def bareMapAlgebra (v : ArrayAction) (s : IsLocal F) (u : IsLocal G) (f : F ⟶ G) :
    bareBarAction v s ⟶ bareBarAction v u :=
  mapAlgebra v _ _ (H.trivialDecoration.restrictDiagram.map f)

lemma preservesTrace_bareMapAlgebra {E : History o F} {D : History o G} {f : F ⟶ G} :
    PreservesTrace (bareTracedAlgebra v s E) (bareTracedAlgebra v u D) (bareMapAlgebra v s u f) ↔
      E.PreservedBy D f :=
  preservesTrace_mapAlgebra.trans (H.trivialDecoration.kept_iff ..)

abbrev decoratedCriterion (H : Decoration) (t : TestBars) (X : TracedAlgebra v o) :=
  H.trivialDecoration.traceCondition (traceCriterion t X)

open Decoration OAI.CategoryTheory.DG.MarkedDG

private lemma decorationAction_mat (s : IsLocal F) (E : History o F)
    (g : H.Plot P) (c : Color (Rectangles H) P) :
    (decorationAction s.algebra g c).cohomology = 𝟙 _ := by
  erw [← cancel_mono (E.link c)]
  unfold decorationAction
  erw [s.unary, CohomologyCat.strict_cohomology, E.unary]
  change E.link c ≫ o.unary (.id c.out) = _
  erw [o.unary_id, comp_id]

def inclusionAt (s : IsLocal F) (c : EdgeColor P) :
    (bareIsLocal s).algebra.cat c ⟶ s.algebra.cat (H.trivialDecoration.color c) :=
  MarkedDG.strict (H.trivialDecoration.fiberMap F c)

instance (s : IsLocal F) (c : EdgeColor P) : IsIso (inclusionAt s c) :=
  inferInstanceAs (IsIso (MarkedDG.Q.map (H.trivialDecoration.fiberMap F c)))

lemma inclusionAt_sq (s : IsLocal F) {I : Type} [Finite I] {w : I → EdgeColor P} {c : EdgeColor P}
    (z : Operation w c) :
    ((bareIsLocal s).algebra.partialAction z).CommSquare (s.algebra.partialAction
        (H.trivialDecoration.operation z))
      (fun i => inclusionAt s (w i)) (inclusionAt s c) :=
  H.trivialDecoration.fiberMap_partialAction F s z

private def decorationIso (s : IsLocal F) (E : History o F) (g : H.Plot Topology.Prism.unit) :
    TestIso t (bareTracedAlgebra v s E) (bareTracedAlgebra v s E) where
  app c := inclusionAt s c ≫ decorationAction s.algebra g _ ≫ inv (inclusionAt s c)
  «over» c := by
    have m :
        (inclusionAt s c ≫ decorationAction s.algebra g _ ≫ inv (inclusionAt s c)).cohomology =
          𝟙 _ := by
      erw [comp_cohomology, comp_cohomology, decorationAction_mat s E, id_comp,
        ← comp_cohomology, IsIso.hom_inv_id, id_cohomology]
    erw [m, id_comp]
  barAction_sq _ e j :=
    let p := inclusionAt_sq s (v.induce e j)
    p.comp ((decorationAction_trivialDecoration s.algebra (v.induce e j) g).comp p.inv)

namespace Recognizable

lemma decorationInvariant (r : Recognizable t X) {E : History o F}
    (n : (decoratedCriterion H t X).allow s E) :
    DecorationInvariant s.algebra := by
  change Nonempty (TestIso t X (bareTracedAlgebra v s E)) at n
  obtain ⟨m⟩ := n
  refine DecorationInvariant.vertex (A := s.algebra) (fun c p => (E.dk_pull c p).qff) ?_
  intro g c
  obtain ⟨a, rfl⟩ := H.trivialDecoration.color.surjective c
  have e : inclusionAt s a ≫ decorationAction s.algebra g _ ≫ inv (inclusionAt s a) = 𝟙 _ :=
    r.trivial m (decorationIso s E g) a
  erw [← cancel_epi (inclusionAt s a), ← cancel_mono (inv (inclusionAt s a)),
    assoc, e, comp_id, IsIso.hom_inv_id]

end Recognizable

private lemma mx (s : IsLocal F)
    {a b : Color (Rectangles H) P} (f : Unary a b) :
    (s.algebra.unary f).cohomology = CohomologyCat.Q.map (fiberUnary F f) := by
  erw [s.unary, CohomologyCat.strict_cohomology]

private lemma trivialMap_unary (h : DecorationInvariant s.algebra)
    {a b : Color (Rectangles H) P} (f : Unary a b) :
    CohomologyCat.Q.map (fiberUnary F f) =
      CohomologyCat.Q.map (fiberUnary F ((H.trivialMap H).unary f)) :=
  ((mx s f).symm.trans (congrArg MarkedDG.Hom.cohomology (h.unary f))).trans
    (mx s ((H.trivialMap H).unary f))

lemma DecorationInvariant.accurate (h : DecorationInvariant s.algebra)
    (E : Trace o (enhancedFamily F)) :
    (H.trivialDecoration.pullTrace E).Accurate ↔ E.Accurate := by
  rw [H.trivialDecoration.pullTrace_accurate]
  refine ⟨fun k => ?_, fun k _ _ _ f => k (H.trivialDecoration.unary f)⟩
  intro P a b f
  erw [trivialMap_unary h]
  exact k (H.forgetDecoration.unary f)

lemma matchable (d : MarkedArrays.CouponCriterion v .plain) (h : DecorationInvariant s.algebra)
    (f : X.image ⟶ bareBarAction v s) [IsIso f] :
    ∃ E : History o F, PreservesTrace X (bareTracedAlgebra v s E) f := by
  have : IsIso f.lower :=
    inferInstanceAs (IsIso ((BarAlgebra.base v).map f))
  obtain ⟨E, e⟩ := H.trivialDecoration.surjective_pullTrace (F := F) (X.trace.raise f.lower)
  have k : X.trace.PreservedBy (H.trivialDecoration.pullTrace E) f.lower :=
    e.symm ▸ X.trace.raise_over f.lower
  have ok : PreservesBarTrace (bareBarAction v s) (H.trivialDecoration.pullTrace E) :=
    (preservesBarTrace_iff f k).mp X.preservesBarTrace
  exact ⟨⟨E, (h.accurate E).mp (accurate_of_preservesBarTrace d (bareIsLocal s) ok)⟩, k⟩

lemma history_eq {f : X.image ⟶ bareBarAction v s} {E D : History o F}
    (h : PreservesTrace X (bareTracedAlgebra v s E) f) (h' : PreservesTrace X
        (bareTracedAlgebra v s D) f) : E = D :=
  H.trivialDecoration.history_injective (History.ext (Trace.PreservedBy.above h h'))

lemma PreservesTrace.cancel {Y Z : TracedAlgebra v o} {f : X.image ⟶ Y.image}
    {g : Y.image ⟶ Z.image}
    (h : PreservesTrace X Y f) (k : PreservesTrace X Z (f ≫ g)) : PreservesTrace Y Z g := by
  have := h.iso
  refine ⟨fun c => ?_⟩
  have : IsIso (f.app c).cohomology := inferInstanceAs (IsIso (MarkedDG.cohomology.map (f.app c)))
  have p := Trace.PreservedBy.sq h c
  erw [← cancel_epi (f.app c).cohomology, p, ← assoc, ← comp_cohomology]
  exact Trace.PreservedBy.sq k c

lemma Recognizable.kept (r : Recognizable t X)
    {f : X.image ⟶ bareBarAction v s} {g : X.image ⟶ bareBarAction v u}
    {E : History o F} {D : History o G}
    (h : PreservesTrace X (bareTracedAlgebra v s E) f) (k : PreservesTrace X
        (bareTracedAlgebra v u D) g)
    (a : F ⟶ G) :
    E.PreservedBy D a ↔ f ≫ bareMapAlgebra v s u a = g := by
  refine (preservesTrace_bareMapAlgebra (v := v) (s := s) (u := u)).symm.trans ?_
  exact ⟨fun m => r.unique (h.comp m) k, fun e => h.cancel (e.symm ▸ k)⟩

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG CylinderMovie _root_.CategoryTheory Category
  MonoidalCategory

variable {v : ArrayAction} {A : CylinderAlgebra .bare} {o : PrismExtension A}

def ContractibleLifts (t : TestBars) (X : TracedAlgebra v o) : Prop :=
  ∀ H : Decoration, DiagramConnected (decoratedCriterion H t X).Solutions

end

end OAI.Geometry.Skein.CouponArray
