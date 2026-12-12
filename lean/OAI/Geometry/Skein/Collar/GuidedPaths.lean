import OAI.Geometry.Skein.Collar.Interpolation
import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation

/-!
Closed expressions represent marked objects. Guided paths relate expressions with equal classes and
transport their movie evaluations.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {h : PhaseMode} {ι : Type}

def BoundaryColor.vac (W : CollaredRegion) : BoundaryColor h := ⟨W, 0⟩

abbrev Expression.Vacuum {a : ι → BoundaryColor h} {b : BoundaryColor h} (t : Expression a b) :
    Prop :=
  t.legs = ∅

namespace Expression.Vacuum

variable {κ : Type} {a : ι → BoundaryColor h} {b : BoundaryColor h}
    {t t' : Expression a b} {c : κ → BoundaryColor h} {f : ∀ i, Expression c (a i)}

lemma unique (ht : t.Vacuum) (ht' : t'.Vacuum) : t = t' :=
  Expression.ext (ht.trans ht'.symm)

lemma sub (ht : t.Vacuum) (hf : disjointUses f) :
    (t.sub f hf).Vacuum := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨_, _, h, _⟩
  exact eq_empty_iff_forall_notMem.mp ht _ h

lemma placement [Finite ι] (p : Placement a b)
    (hf : ∀ i, (f i).Vacuum) (h : disjointUses f) :
    (p.expression.sub f h).Vacuum := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro w ⟨l, _, hl, g, hg, _⟩
  obtain ⟨i, rfl⟩ : ∃ i, l = Input.v i :=
    p.has_induction (P := fun l _ => ∃ i, l = Input.v i)
      (fun i _ => ⟨i, rfl⟩) _ _ hl
  exact eq_empty_iff_forall_notMem.mp (hf i) _ hg

lemma placement_empty [IsEmpty ι] (p : Placement a b) :
    p.expression.Vacuum := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨i, _⟩, _⟩
  exact isEmptyElim i

lemma phaseChange {h' : PhaseMode} (σ : PhaseChange h h') (ht : t.Vacuum) :
    (σ.expression t).Vacuum := by
  change _ '' t.legs = ∅
  rw [ht, image_empty]

end Expression.Vacuum

lemma Expression.vac_vacuum {a : ι → BoundaryColor h} {b : BoundaryColor h}
    [Finite ι] (h : b.Flat) :
    (Placement.vac a b h).expression.Vacuum := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨_, h⟩, _⟩
  exact h

lemma Expression.vac_field_zero {W : CollaredRegion} {a : ι → BoundaryColor h} [IsEmpty ι] :
    (Placement.vac a (.vac W) rfl).expression.configuration.field = 0 :=
  (Placement.vac_expression_field rfl).trans (CollaredRegion.baseline_zero ..)

open OAI.CategoryTheory.DG

def ClosedExpression.vac (b : BoundaryColor h) (hb : b.Flat) : ClosedExpression b :=
  (Placement.vac (ι := Fin 0) _ b hb).expression

lemma ClosedExpression.vacuum_vac (b : BoundaryColor h) (hb : b.Flat) :
    Expression.Vacuum (ι := Fin 0) (ClosedExpression.vac b hb) :=
  Expression.vac_vacuum (ι := Fin 0) hb

lemma ClosedExpression.wire_vac_field (b : BoundaryColor h) (hb : b.Flat) :
    (basedTangleEquiv _ (ClosedExpression.vac b hb).wire).field =
      b.region.baseline b.boundaryData.sideLabels :=
  Placement.vac_expression_field (ι := Fin 0) hb

lemma ClosedExpression.wire_vac_zero (b : BoundaryColor h) (hb : b.Flat)
    (h : b.boundaryData.sideLabels false = 0)
    (x : EnhancedSewing.PhasedTangle b.site) (hx : (basedTangleEquiv _ x).field = 0) :
    (ClosedExpression.vac b hb).wire = x := by
  have h₀ : b.boundaryData.sideLabels = fun _ => 0 :=
    funext fun | false => h | true => hb.symm.trans h
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  rw [wire_vac_field, h₀, CollaredRegion.baseline_zero, hx]

lemma ClosedExpression.wire_vac (W : CollaredRegion) :
    (ClosedExpression.vac (h := h) (.vac W) rfl).wire = emptyTangle :=
  (basedTangleEquiv _).injective (DecoratedTangle.ext (Expression.vac_field_zero (ι := Fin 0)))

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing

variable {h : PhaseMode}

structure MarkedObject (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (a : BoundaryColor h) where
  closedExpression : ClosedExpression a
  wire : EnhancedSewing.PhasedTangle a.site
  wire_eq : closedExpression.wire = wire
  label : (E.obj ctx⟦a⟧).Obj
  label_eq : E.closedTermValue (c := a) closedExpression.erase = label

def ClosedExpression.markedObject {a : BoundaryColor h} (s : ClosedExpression a) (E) :
    MarkedObject E a :=
  ⟨s, s.wire, rfl, _, rfl⟩

namespace MarkedObject

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {a b c : BoundaryColor h}

lemma ext {x y : MarkedObject E a} (h : x.closedExpression = y.closedExpression) : x = y := by
  rcases x with ⟨_, _, rfl, _, rfl⟩
  rcases y with ⟨_, _, rfl, _, rfl⟩
  exact congrArg (fun s => ClosedExpression.markedObject s E) h

lemma surjective (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (a : BoundaryColor h) :
    Function.Surjective (wire : MarkedObject E a → _) := by
  intro x
  obtain ⟨s, rfl⟩ := ClosedExpression.wire_surj a x
  exact ⟨s.markedObject E, rfl⟩

def rewire (x : MarkedObject E a) (w) (h : x.wire = w) : MarkedObject E a :=
  {x with wire := w, wire_eq := x.wire_eq.trans h}

def relabel (x : MarkedObject E a) (u) (h : x.label = u) : MarkedObject E a :=
  {x with label := u, label_eq := x.label_eq.trans h}

def ofWire (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (a : BoundaryColor h)
    (w : EnhancedSewing.PhasedTangle a.site) :
    MarkedObject E a :=
  let h := surjective E a w
  rewire h.choose w h.choose_spec

abbrev Vacuum (x : MarkedObject E a) : Prop :=
  Expression.Vacuum x.closedExpression

lemma Vacuum.unique {x y : MarkedObject E a} (hx : x.Vacuum) (hy : y.Vacuum) :
    x = y :=
  ext (Expression.Vacuum.unique hx hy)

def vac (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (a : BoundaryColor h)
    (ha : a.Flat) :
    MarkedObject E a :=
  (ClosedExpression.vac a ha).markedObject E

lemma vacuum_vac (a) (ha) :
    (vac E a ha).Vacuum :=
  ClosedExpression.vacuum_vac a ha

lemma label_record (x : MarkedObject E a) :
    E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0)))
      ((erase h).raw.map (geometricArrow x.closedExpression)) = x.label := by
  rw [erase_geometricArrow]
  exact x.label_eq

def one (t : UnaryExpression a b) (x : MarkedObject E a) : MarkedObject E b where
  closedExpression := t.act x.closedExpression
  wire := t.uno.obj x.wire
  wire_eq := (t.act_wire _).trans (congrArg _ x.wire_eq)
  label := (E.map t.erased).obj x.label
  label_eq := by
    unfold SplitDiagram.closedTermValue
    rw [← erase_geometricArrow, t.geometricArrow_act, Functor.map_comp,
        erase_geometricArrow t.expression,
      SplitDiagram.nullaryObject_comp _ _ _ t.erased, x.label_record]

def both (x : MarkedObject E a) (y : MarkedObject E b) :
    (E.obj ctx⟦a, b⟧).Obj :=
  E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0)))
    ((erase h).raw.map (geometricPair x.closedExpression y.closedExpression))

lemma both_stereo (x : MarkedObject E a) (y : MarkedObject E b) :
    x.both y = E.nullaryObject (inferInstanceAs (IsEmpty (Fin 0)))
      (classPair x.closedExpression.erase y.closedExpression.erase) :=
  congrArg (E.nullaryObject _) (erase_geometricPair _ _)

lemma peel_both (x : MarkedObject E a) (y : MarkedObject E b) :
    (E.splitPartition (ContextPartition.first a ctx⟦b⟧)).obj (x.both y) = (x.label,y.label) := by
  rw [both, SplitDiagram.splitPartition, split_nullaryObject, ← splitPair_fst, ← splitPair_snd,
    ← Functor.map_comp, ← Functor.map_comp, geometricPair_fst, geometricPair_snd,
    x.label_record, y.label_record]

def two (t : BinaryExpression a b c) (x : MarkedObject E a) (y : MarkedObject E b) :
    MarkedObject E c where
  closedExpression := t.act x.closedExpression y.closedExpression
  wire := t.two.obj x.wire y.wire
  wire_eq := (t.act_wire _ _).trans (congrArg₂ _ x.wire_eq y.wire_eq)
  label := (E.map t.erased).obj (x.both y)
  label_eq := by
    unfold SplitDiagram.closedTermValue
    rw [← erase_geometricArrow, t.geometricArrow_act, Functor.map_comp,
        erase_geometricArrow t.expression,
      SplitDiagram.nullaryObject_comp _ _ _ t.erased]
    rfl

lemma Vacuum.one (t : UnaryExpression a b) (p : Placement ctx⟦a⟧.color b)
    (ht : t.expression = p.expression)
    {x : MarkedObject E a} (hx : x.Vacuum) :
    (x.one t).Vacuum := by
  change Expression.Vacuum (t.act x.closedExpression)
  unfold UnaryExpression.act
  rw [ht]
  apply Expression.Vacuum.placement
  intro i
  change Fin 1 at i
  fin_cases i
  exact hx

end MarkedObject

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.DG
open Skein EnhancedSewing PhasedTangle BallGerm CylinderMovie

variable {h : PhaseMode} {a b : BoundaryColor h}
variable {K : BallOperations} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

def IsRealizedPath (m n : ClosedExpression a) (c : ℝ → DecoratedTangle (site a.site)) : Prop :=
  ∃ f : Topology.Prism.interval → ClosedExpression a, Expression.SmoothlyRealizable f ∧
    f 0 = m ∧ f 1 = n ∧ ∀ t, decoratedTangle (f t).wire = c t.val

section
variable {m n : ClosedExpression a} {c : ℝ → DecoratedTangle (site a.site)}

theorem IsRealizedPath.erase (h : IsRealizedPath m n c) : m.erase = n.erase := by
  obtain ⟨_, hf, rfl, rfl, _⟩ := h
  exact hf.erase 0 1

theorem IsRealizedPath.start (h : IsRealizedPath m n c) : decoratedTangle m.wire = c 0 := by
  obtain ⟨_, _, rfl, _, e⟩ := h
  exact e 0

theorem IsRealizedPath.finish (h : IsRealizedPath m n c) : decoratedTangle n.wire = c 1 := by
  obtain ⟨_, _, _, rfl, e⟩ := h
  exact e 1

theorem IsRealizedPath.congr (h : IsRealizedPath m n c) {c'}
    (e : Set.EqOn c c' unitIntervalSet) : IsRealizedPath m n c' := by
  obtain ⟨_, hf, l, r, p⟩ := h
  exact ⟨_, hf, l, r, fun t => (p t).trans (e t.prop)⟩

end

theorem MarkedObject.label_congr {x y : MarkedObject E a} (e : x.closedExpression.erase =
      y.closedExpression.erase) :
    x.label = y.label := by
  rw [← x.label_eq, e, y.label_eq]

structure MovieEvaluation (K : BallOperations) [HasMovieOperations]
    (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) where
  evaluate {a : BoundaryColor h} (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    (Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).cohomHom x.label y.label
  honest {a : BoundaryColor h} (x y : MarkedObject E a) : BallGerm.RespectsRelations (evaluate x y)
  degree {a : BoundaryColor h} (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    Morita.Homogeneous (degree F) (evaluate x y F)
  idle {a : BoundaryColor h} (x : MarkedObject E a) :
    evaluate x x (idle K _) = (Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one x.label
  splice {a : BoundaryColor h} (x y z : MarkedObject E a) (G : WireMovie K y.wire z.wire)
    (F : WireMovie K x.wire y.wire) :
    evaluate x z (splice G F) = evaluate y z G ⋄ evaluate x y F
  evaluate_placeUnary {a b : BoundaryColor h} (t : UnaryExpression a b) (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    evaluate (x.one t) (y.one t) (mapWire t.uno F) =
      mapH ((E.map t.erased).map x.label y.label) (evaluate x y F)
  motion {a : BoundaryColor h} (x y : MarkedObject E a) (j : ObjectPath (decoratedTangle x.wire) (decoratedTangle y.wire)) :
    IsRealizedPath x.closedExpression y.closedExpression j.curve →
    HEq (evaluate x y (j.trace K)) ((Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).one x.label)

namespace MovieEvaluation
variable [HasMovieOperations] (T : MovieEvaluation K E)

abbrev linear (x y : MarkedObject E a) :
    CylinderMovie.SkeinModule K (decoratedTangle x.wire) (decoratedTangle y.wire) →ₗ[ℂ]
      (Morita.IndexedCategory.ofCategory (E.obj ctx⟦a⟧)).cohomHom x.label y.label :=
  (T.honest x y).lift

theorem linear_classOf (x y : MarkedObject E a) (F : WireMovie K x.wire y.wire) :
    T.linear x y (classOf F) = T.evaluate x y F :=
  (T.honest ..).lift_classOf _

theorem via (x y : MarkedObject E a) {F G : WireMovie K x.wire y.wire} (e : classOf F = classOf G) :
    T.evaluate x y F = T.evaluate x y G := by
  rw [← T.linear_classOf, e, T.linear_classOf]

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set
open EnhancedSewing PhasedTangle FramedFamily OAI.CategoryTheory.DG CylinderMovie

variable {h : PhaseMode} {b : BoundaryColor h}

local notation "I" => Topology.Prism.interval

lemma IsRealizedPath.from_interval (x : I → ClosedExpression b)
    (ready : Expression.SmoothlyRealizable x)
    (wide : DecoratedTangleFamily (vec ℝ) (s := unitIntervalSet) (fun t => decoratedTangle
          (x t).wire)) :
    ∃ j : ObjectPath (decoratedTangle (x 0).wire) (decoratedTangle (x 1).wire),
      IsRealizedPath (x 0) (x 1) j.curve := by
  obtain ⟨r, hr⟩ := exists_retract (s := unitIntervalSet) ⟨_, (0 : I).prop⟩
  have hd : SmoothChangeOn R (vec ℝ) unitIntervalSet unitIntervalSet id :=
    ⟨fun _ h => h, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩
  let f (t : I) := decoratedTangle (x t).wire
  exact ⟨⟨fun t => f (r t), congrArg f (hr 0), congrArg f (hr 1),
    (wide r hr).reparam hd⟩, x, ready, rfl, rfl, fun t => (congrArg f (hr t)).symm⟩

variable {L : InputLabels h (Fin 0)}

lemma IsRealizedPath.of_labeledPlacement {x y : ClosedExpression b}
    (r : I → LabeledPlacement ctx⟦⟧.color b L)
    (same : ∀ t u, (r t).Equivalent (r u))
    (wide : ∀ k, EmbeddingFamily (vec ℝ) (fun t => (r t).embeddings k))
    (left : Expression.ofPresentation (r 0) = x)
    (right : Expression.ofPresentation (r 1) = y) :
    ∃ j : ObjectPath (decoratedTangle x.wire) (decoratedTangle y.wire),
      IsRealizedPath x y j.curve := by
  subst x; subst y
  apply IsRealizedPath.from_interval (fun t => Expression.ofPresentation (r t))
    ⟨L, r, ⟨same, fun i => (wide i).pp⟩, rfl⟩
  have fills (l : Input h (Fin 0)) :
      ∃ z : DecoratedTangle (inputColor ctx⟦⟧.color l).background,
        assignInputs (a := ctx⟦⟧.color) 0 l = z.field := by
    cases l with
    | v i => exact Fin.elim0 i
    | mark g => exact ⟨g.obj,rfl⟩
  choose z hz using fills
  have e (t : I) : (Expression.configuration (ι := Fin 0) (Expression.ofPresentation (r t))) =
      (r t).op.insert (fun i => z (L.label i)) := by
    apply DecoratedTangle.ext
    rw [Expression.configuration_field, Expression.ofPresentation_actOnField, CompatibleEmbeddings.op_act_field]
    exact congrArg _ (funext fun i => hz _)
  change DecoratedTangleFamily (vec ℝ) (s := unitIntervalSet) (fun t => Expression.configuration
      (ι := Fin 0) (Expression.ofPresentation (r t)))
  simp only [e]
  exact (opFamily (P := vec ℝ) (s := unitIntervalSet)
      (a := fun _ i => (inputColor ctx⟦⟧.color (L.label i)).boundaryData) (b := fun _ => b.boundaryData)
      r (fun _ => .const _) (.const _) wide).insert_family
    (show IsCompact unitIntervalSet from isCompact_Icc) _ (fun _ => .const _)

end

end OAI.Geometry.Skein.Collar

/-! ## `IsRealizedPath` motions -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set
open EnhancedSewing PhasedTangle FramedFamily OAI.CategoryTheory.DG CylinderMovie

variable {h : PhaseMode} {b : BoundaryColor h}

lemma embeddingFamily_mix {U V : CollaredRegion} {p q : Embedding U V}
    (e : p.Equivalent q) (l : Align p q p q) :
    EmbeddingFamily (vec ℝ) (fun t : unitInterval => Interpolation.interpolate e l t) := by
  intro ρ hρ
  exact SmoothEmbedding.mix (.const p) (.const q) (fun _ => e) (fun _ => l)
    ((reparam_of_affine (f := id) (.id ..) (fun _ => rfl) ρ hρ).smooth)

lemma ClosedExpression.isRealizedPath {x y : ClosedExpression b} (e : x.erase = y.erase) :
    ∃ j : ObjectPath (decoratedTangle x.wire) (decoratedTangle y.wire),
      IsRealizedPath x y j.curve := by
  obtain ⟨L, p, q, rfl, rfl, h⟩ := Expression.erase_eq.mp e
  exact IsRealizedPath.of_labeledPlacement (fun t => h.interpolate t)
    (fun t u => (h.equivalent_dub t).symm.trans (h.equivalent_dub u))
    (fun i => embeddingFamily_mix (h.g i) (h.align i i))
    (congrArg Expression.ofPresentation h.dub_zero)
    (congrArg Expression.ofPresentation h.dub_one)

end

end OAI.Geometry.Skein.Collar
