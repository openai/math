import OAI.Geometry.Skein.Collar.ExpressionFamilies
import OAI.Geometry.Skein.Collar.SmoothFamilies
import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope

/-!
Geometric expressions act as spatial operations, with specified behavior under reflection, phase
forgetting and empty substitution.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

abbrev BoundaryColor.Fields (b : BoundaryColor h) := Field (Inner b.region.chamber)

def assignInputs {a : ι → BoundaryColor h} (u : ∀ i, (a i).Fields) :
    ∀ l, (inputColor a l).Fields
  | .v i => u i
  | .mark g => g.obj.field

lemma ActivePlacement.cast_actOnField [Finite ι] {a' : ι → BoundaryColor h} (p : ActivePlacement a b)
    (e : ∀ i, a i = a' i)
    (u : ∀ i, (a i).Fields) (v : ∀ i, (a' i).Fields)
    (k : ∀ i, HEq (u i) (v i)) :
    (p.cast e).actOnField v = p.actOnField u := by
  cases funext e
  cases funext fun i => eq_of_heq (k i)
  rfl

lemma Reindex.map_actOnField {D : InputLabels h ι} (e : Reindex L D)
    (p : LabeledPlacement a b L) (u : ∀ i, (a i).Fields) :
    (e.map p).actOnField (fun k => assignInputs u (D.label k)) =
      p.actOnField (fun k => assignInputs u (L.label k)) := by
  unfold Reindex.map
  refine (ActivePlacement.cast_actOnField _ _ (fun k => assignInputs u (L.label (e.f k))) _ ?_).trans
    (p.pre_actOnField e.f e.bij (fun k => assignInputs u (L.label k)))
  intro k
  rw [e.lab]

namespace Expression

variable {t : Expression a b} {i : ι}

lemma embedding_unique {g g'} (h : t.HasLeg (.v i) g) (h' : t.HasLeg (.v i) g') :
    g = g' := by
  obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
  obtain ⟨k, e⟩ := h
  obtain ⟨k', e'⟩ := h'
  cases L.sep (congrArg Sigma.fst e) (congrArg Sigma.fst e')
  exact eq_of_heq (Sigma.ext_iff.mp (e.symm.trans e')).2

def actOnField (t : Expression a b) (u : ∀ i, (a i).Fields) : b.Fields :=
  t.exists_labeledPlacement.choose_spec.choose.actOnField (fun k => assignInputs u
      (InputLabels.label _ k))

lemma ofPresentation_actOnField (p : LabeledPlacement a b L) (u : ∀ i, (a i).Fields) :
    (ofPresentation p).actOnField u = p.actOnField (fun k => assignInputs u (L.label k)) := by
  suffices aux :
      ∀ (D : InputLabels h ι) (q : LabeledPlacement a b D), ofPresentation q = ofPresentation p →
      q.actOnField (fun k => assignInputs u (D.label k)) = p.actOnField (fun k => assignInputs u (L.label k)) from
    aux _ _ ((ofPresentation p).exists_labeledPlacement.choose_spec.choose_spec)
  intro D q h
  obtain ⟨e, rfl⟩ := Reindex.exists_map h.symm
  exact e.map_actOnField ..

lemma one_actOnField (l) (u : ∀ i, (a i).Fields) :
    (one a l).actOnField u = assignInputs u l := by
  rw [one, ofPresentation_actOnField, single, CompatibleEmbeddings.unit_actOnField]

lemma bind_actOnField (f : ∀ i, Expression c (a i)) (l) (u : ∀ i, (c i).Fields) :
    (bind f l).actOnField u = assignInputs (fun i => (f i).actOnField u) l := by
  cases l
  · rfl
  · exact one_actOnField ..

lemma sub_actOnField (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf)
    (u : ∀ i, (c i).Fields) :
    (t.sub f hf).actOnField u = t.actOnField fun i => (f i).actOnField u := by
  obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
  choose J q e using fun k => (bind f (L.label k)).exists_labeledPlacement
  rw [← expose_graft p hf q (fun k => (e k).symm), ofPresentation_actOnField, ofPresentation_actOnField]
  refine (p.subst_actOnField (fun x : Sigma (fun k => (J k).Index) =>
      (inputColor c ((J x.1).label x.2)).boundaryData)
    sigma_split q (fun x => assignInputs u ((J x.1).label x.2))).trans
    (congrArg p.actOnField (funext fun k => ?_))
  rw [← bind_actOnField, ← e, ofPresentation_actOnField]

lemma expression_actOnField [Finite ι] (w : Placement a b) (u : ∀ i, (a i).Fields) :
    w.expression.actOnField u = w.active.actOnField (fun i => u i) :=
  ofPresentation_actOnField ..

end Expression

namespace Expression

lemma phaseChange_actOnField {h' : PhaseMode} (s : PhaseChange h h') (p : LabeledPlacement a b L)
    (u : ∀ i, (s.color (a i)).Fields)
    (v : ∀ l, (s.color (inputColor a l)).Fields)
    (e : ∀ l, HEq (v l) (assignInputs (a := s.color ∘ a) u (s.input l))) :
    (s.expression (ofPresentation p)).actOnField u = (s.activePlacement p).actOnField
      (fun k => v (L.label k)) :=
  (congrArg (fun t => actOnField t u) (s.expression_expose p)).trans
    ((ofPresentation_actOnField (s.labeledPlacement p) u).trans (ActivePlacement.cast_actOnField
          (s.activePlacement p) _ _ _ (fun k => e (L.label k))))

lemma minus_actOnField (t : Expression a b) (u : ∀ i, (a i).Fields) :
    (PhaseChange.minus.expression t).actOnField u = t.actOnField u := by
  obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
  rw [ofPresentation_actOnField]
  refine (phaseChange_actOnField .minus p u (assignInputs u) ?_).trans
    (p.minus_actOnField (fun k => assignInputs u (L.label k)))
  rintro (_|_) <;> rfl

lemma forget_actOnField (t : Expression a b) (u : ∀ i, (a i).Fields) :
    (PhaseChange.forget.expression t).actOnField (fun i => forgetMarkPhase ∘ u i) =
      forgetMarkPhase ∘ t.actOnField u := by
  obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
  rw [ofPresentation_actOnField]
  refine (phaseChange_actOnField .forget p (fun i => forgetMarkPhase ∘ u i) (fun l => forgetMarkPhase ∘
        assignInputs u l) ?_).trans
    (p.forget_actOnField (fun k => assignInputs u (L.label k)))
  rintro (_|_) <;> rfl

lemma frame_actOnField_congr (t : Expression a b) {u v : ∀ i, (a i).Fields}
    (e : ∀ i, (u i).frame = (v i).frame) :
    (t.actOnField u).frame = (t.actOnField v).frame := by
  change Field.frame (forgetMarkPhase ∘ t.actOnField u) = Field.frame (forgetMarkPhase ∘
      t.actOnField v)
  have h : (fun i => forgetMarkPhase ∘ u i) = (fun i => forgetMarkPhase ∘ v i) :=
    funext fun _ => funext fun _ => Fiber.ext (congrFun (e _) _) rfl
  rw [← forget_actOnField, ← forget_actOnField, h]

lemma frame_forget_actOnField (t : Expression a b) (u : ∀ i, (a i).Fields) :
    ((PhaseChange.forget.expression t).actOnField u).frame = (t.actOnField u).frame := by
  change _ = Field.frame (forgetMarkPhase ∘ t.actOnField u)
  rw [← forget_actOnField]
  exact frame_actOnField_congr _ (fun _ => rfl)

lemma actOnField_congr (t : Expression a b) {u v : ∀ i, (a i).Fields}
    (e : ∀ i ∈ t.used, u i = v i) :
    t.actOnField u = t.actOnField v := by
  obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
  rw [ofPresentation_actOnField, ofPresentation_actOnField]
  refine congrArg p.actOnField (funext fun k => ?_)
  cases h : L.label k
  · exact e _ ((used_expose p).mpr ⟨k, h⟩)
  · rfl

end Expression

namespace Expression

abbrev SpatialOperationOp (a : ι → BoundaryColor h) (b : BoundaryColor h) (w : Set ι) :=
  Insertion (fun i : w => (a i).background) b.background

variable {w : Set ι}

structure Realizes (t : Expression a b) (F : SpatialOperationOp a b w) : Prop where
  used : t.used = w
  raw (u x) : (∀ i, (u i.val).frame = (x i).w) → (t.actOnField u).frame = (F.insertRaw x).w
  act (u x) : (∀ i, u i.val = (x i).field) → t.actOnField u = (F.insert x).field
  leg (i : w) (g) : t.HasLeg (.v i.val) g → F.placements i = g.ambient
  gauge : F.gauges = 1

lemma Realizes.ext {t : Expression a b} {F G : SpatialOperationOp a b w}
    (h : Realizes t F) (k : Realizes t G) : F = G := by
  classical
  refine Insertion.ext ?_ (h.gauge.trans k.gauge.symm) ?_ ?_
  · intro i
    obtain ⟨g, hg⟩ : i.val ∈ t.used := h.used.symm ▸ i.prop
    rw [h.leg _ _ hg, k.leg _ _ hg]
  · funext x
    let u (i) : (a i).Fields :=
      if hi : i ∈ w then makeField (x ⟨i, hi⟩).w 1 else 0
    have e (i : w) : (u i).frame = (x i).w := by rw [show u i = _ from dite_eq_left i.prop]
    exact tangle_ext ((h.raw u x e).symm.trans (k.raw u x e))
  · funext x
    let u (i) : (a i).Fields :=
      if hi : i ∈ w then (x ⟨i, hi⟩).field else 0
    have e (i : w) : u i = (x i).field := dite_eq_left i.prop
    exact DecoratedTangle.ext ((h.act u x e).symm.trans (k.act u x e))

lemma realizes_placement [Finite ι] (w : Placement a b) :
    Realizes w.expression w.active.op where
  used := w.used_expression
  raw u x e := by
    rw [expression_actOnField]
    exact (w.active.raw_w x _ (fun _ => (e _).symm)).symm
  act u x e := by
    rw [expression_actOnField, w.active.op_act_field]
    exact congrArg _ (funext e)
  leg i g hg := by rw [embedding_unique hg (w.has i.prop)]; rfl
  gauge := rfl

variable {t : Expression a b} {F : SpatialOperationOp a b w}

lemma Realizes.minus (h : Realizes t F) :
    Realizes (PhaseChange.minus.expression t) F.opposite where
  used := (PhaseChange.minus.expression_used _).trans h.used
  raw u x e := by
    rw [minus_actOnField]
    exact h.raw _ (fun i => undecoratedBack (a i).background (x i)) e
  act u x e := by
    rw [minus_actOnField]
    exact h.act _ (fun i => decoratedTangleBack (a i).background (x i)) e
  leg i g hg := by
    obtain ⟨⟨l, d⟩, hd, e⟩ := hg
    cases l
    · cases e
      exact congrArg Manifold.Collars.OrientedEmbedding.neg (h.leg _ d hd)
    · cases e
  gauge := h.gauge

lemma Realizes.forget (h : Realizes t F) :
    Realizes (PhaseChange.forget.expression t) F.forget where
  used := (PhaseChange.forget.expression_used _).trans h.used
  raw u x e := by
    rw [frame_forget_actOnField]
    exact h.raw u x e
  act u x e := by
    have agree : ∀ i ∈ (PhaseChange.forget.expression t).used, u i = forgetMarkPhase ∘ u i := by
      rw [PhaseChange.expression_used, h.used]
      intro i hi
      rw [show u i = _ from e ⟨i, hi⟩]
      exact Field.ext rfl (x _).phase_one
    have ev (i : w) : (u i).frame = (x i).tangle.w :=
      congrArg Field.frame (e i)
    rw [actOnField_congr _ agree, forget_actOnField]
    exact Field.ext (h.raw u (fun i => (x i).tangle) ev) rfl
  leg i g hg := by
    obtain ⟨⟨l, d⟩, hd, e⟩ := hg
    cases l
    · cases e
      exact h.leg i _ hd
    · cases e
  gauge := rfl

end Expression

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open _root_.CategoryTheory SpatialAlgebra
variable {P Q : Topology.Prism}

/-- World color, constant at one color. -/
abbrev BoundaryColor.realizeSpatial (P : Topology.Prism) (c : BoundaryColor h) :
    Color (allSignatures h) P :=
  ⟨c.region.chamber, fun _ => c.background, fun _ => trivial, .const _⟩

abbrev SpatialOperation (P : Topology.Prism) (a : ι → BoundaryColor h) (b : BoundaryColor h) :=
  Operation (BoundaryColor.realizeSpatial P ∘ a) (BoundaryColor.realizeSpatial P b)

abbrev RealizesFamily (t : P → Expression a b) (z : SpatialOperation P a b) :=
  ∀ p, Expression.Realizes (t p) (z.op p)

lemma RealizesFamily.unique {t : P → Expression a b} {z z' : SpatialOperation P a b}
    (h : RealizesFamily t z) (h' : RealizesFamily t z') :
    z = z' := by
  obtain ⟨u, m⟩ := z
  obtain ⟨v, m'⟩ := z'
  cases (h P.point).used.symm.trans (h' P.point).used
  exact congrArg (Operation.mk _) (OperationFamily.ext (fun p => (h p).ext (h' p))
      (funext fun _ => funext fun _ => Unit.ext ..))

def PiecewiseActive.operationFamily [Finite ι] {r : P → ActivePlacement a b}
    (hr : PiecewiseActive r) :
    OperationFamily (BoundaryColor.realizeSpatial P ∘ a) (BoundaryColor.realizeSpatial P b) :=
  plainOperationFamily _ (opPP_const r hr.strokes)

namespace Input
variable (P a)

def operation (l : Input h ι) : SpatialOperation P a (inputColor a l) :=
  match l with
  | .v i => .var _ i
  | .mark g => .null _ ⟨fun _ => g.obj, .const _⟩

lemma used (l : Input h ι) (i) :
    i ∈ (l.operation a P).used ↔ l = v i := by
  cases l
  · exact (mem_singleton_iff).trans (eq_comm.trans (v.injEq ..).symm.to_iff)
  · simp [operation, Operation.null]

lemma raw (l : Input h ι) (p : P) (u x)
    (e : ∀ i : (l.operation a P).used, (u i.val).frame = (x i).w) :
    (assignInputs (a := a) u l).frame = (((l.operation a P).op p).insertRaw x).w := by
  cases l
  · exact e ⟨_, rfl⟩
  · rfl

lemma act (l : Input h ι) (p : P) (u x)
    (e : ∀ i : (l.operation a P).used, u i.val = (x i).field) :
    assignInputs (a := a) u l = (((l.operation a P).op p).insert x).field := by
  cases l
  · exact e ⟨_, rfl⟩
  · rfl

lemma gauge (l : Input h ι) (p : P) :
    ((l.operation a P).op p).gauges = 1 := by
  cases l
  · rfl
  · exact funext fun i => i.prop.elim

end Input

abbrev toLeg {a b : BoundaryColor h} (g : Embedding a.region b.region) :
    SpatialAlgebra.Leg (allSignatures h) a.region.chamber b.region.chamber := ⟨g.ambient, 1, ()⟩

lemma Input.phaseMorphism (l : Input h ι) (g : Embedding (inputColor a l).region b.region)
    {i} (g' : Embedding (a i).region b.region) (e : (⟨l, g⟩ : Collar.Leg a b) = ⟨.v i, g'⟩)
    (p : P) (hi : i ∈ (l.operation a P).used) :
    ((l.operation a P).leg p hi).seq (toLeg g) = toLeg g' := by
  cases e
  exact Leg.id_seq (toLeg g')

lemma Expression.Realizes.mkLeg {t : Expression a b} {p} {z : SpatialOperation P a b}
    (used : t.used = z.used)
    (raw : ∀ (u : ∀ i, (a i).Fields) x, (∀ i : z.used, (u i).frame = (x i).w) →
      (t.actOnField u).frame = ((z.op p).insertRaw x).w)
    (act : ∀ (u : ∀ i, (a i).Fields) x, (∀ i : z.used, u i = (x i).field) →
      t.actOnField u = ((z.op p).insert x).field)
    (leg : ∀ i (hi : i ∈ z.used) g, t.HasLeg (.v i) g → z.leg p hi = toLeg (a := a i) g) :
    Realizes t (z.op p) := by
  refine ⟨used, raw, act, fun i g hg => congrArg Leg.embedding (leg _ i.prop g hg), ?_⟩
  funext i
  obtain ⟨g, hg⟩ : i.val ∈ t.used := used.symm ▸ i.prop
  exact congrArg Leg.gauge (leg _ i.prop g hg)

lemma disjointUses_input (a : ι → BoundaryColor h) (P) (L : InputLabels h ι) :
    DisjointUses (fun k => (L.label k).operation a P) :=
  fun _ _ _ hi hj => L.sep ((Input.used ..).mp hi) ((Input.used ..).mp hj)

lemma PiecewiseActive.realizesFamily {r : P → LabeledPlacement a b L} (hr : PiecewiseActive r) :
    RealizesFamily (fun p => Expression.ofPresentation (r p))
      (hr.operationFamily.useOperations _ (disjointUses_input a P L)) := by
  intro p
  apply Expression.Realizes.mkLeg
  · ext i
    rw [Expression.used_expose, OperationFamily.used_useOperations]
    exact exists_congr fun k => (Input.used a P (L.label k) i).symm
  · intro u x e
    rw [Expression.ofPresentation_actOnField]
    let v k := (((L.label k).operation a P).op p).insertRaw (fun i => x ⟨_, k, i.prop⟩)
    exact ((r p).raw_w v _ (fun k =>
      (Input.raw a P _ p u _ (fun i => e ⟨_, k, i.prop⟩)).symm)).symm
  · intro u x e
    rw [Expression.ofPresentation_actOnField]
    let v k := (((L.label k).operation a P).op p).insert (fun i => x ⟨_, k, i.prop⟩)
    change _ = ((r p).op.insert v).field
    rw [CompatibleEmbeddings.op_act_field]
    exact congrArg _ (funext fun k =>
      Input.act a P _ p u _ (fun i => e ⟨_, k, i.prop⟩))
  · rintro i hi g ⟨k, e⟩
    have h : i ∈ ((L.label k).operation a P).used :=
      (Input.used ..).mpr (congrArg Sigma.fst e)
    exact (hr.operationFamily.leg_useOperations _ _ p k h).trans
      (Input.phaseMorphism (L.label k) _ g e p h)

lemma Expression.SmoothlyRealizable.exists_realizeSpatial {t : P → Expression a b}
    (ht : Expression.SmoothlyRealizable t) :
    ∃ z, RealizesFamily t z :=
  let ⟨_, _, hr, e⟩ := ht
  e.symm ▸ ⟨_, hr.realizesFamily⟩

lemma Expression.exists_realizes (t : Expression a b) {w : Set ι} (hw : t.used = w) :
    ∃ F : SpatialOperationOp a b w, Realizes t F := by
  obtain ⟨z, hz⟩ :=
    (Expression.SmoothlyRealizable.const (P := Topology.Prism.unit) t).exists_realizeSpatial
  have e := hz Topology.Prism.unit.point
  cases hw.symm.trans e.used
  exact ⟨_, e⟩

def Expression.op (t : Expression a b) {w : Set ι} (hw : t.used = w) :
    SpatialOperationOp a b w :=
  (exists_realizes t hw).choose

lemma Expression.realizes_op (t : Expression a b) {w : Set ι} (hw : t.used = w) :
    Realizes t (op t hw) :=
  (exists_realizes t hw).choose_spec

namespace ExpressionFamily

def operation (t : ExpressionFamily P a b) : SpatialOperation P a b :=
  ⟨t.used, plainOperationFamily (fun p => (t.expressionAt p).op (t.used_at p)) (by
    obtain ⟨⟨w, m⟩, hz⟩ := t.smoothlyRealizable.exists_realizeSpatial
    have : w = t.used := (hz P.point).used.symm.trans (t.used_at _)
    subst w
    have e : (fun p => (t.expressionAt p).op (t.used_at p)) = m.op :=
      funext fun p => (Expression.realizes_op ..).ext (hz p)
    rw [e]
    exact m.pp)⟩

lemma realizesFamily (t : ExpressionFamily P a b) : RealizesFamily t.expressionAt t.operation :=
  fun p => Expression.realizes_op _ (t.used_at p)

lemma operation_leg (t : ExpressionFamily P a b) (p) {i} (hi : i ∈ t.used) {g}
    (hg : (t.expressionAt p).HasLeg (.v i) g) :
    t.operation.leg p hi = toLeg g :=
  Leg.ext ((t.realizesFamily p).leg ⟨i, hi⟩ g hg)
    (congrFun (t.realizesFamily p).gauge ⟨i, hi⟩) rfl

lemma operation_sub [Finite ι] (t : ExpressionFamily P a b)
    (f : ∀ i, ExpressionFamily P c (a i)) (hf) :
    (t.sub f hf).operation = t.operation.sub (fun i => (f i).operation) hf := by
  apply (t.sub f hf).realizesFamily.unique
  intro p
  apply Expression.Realizes.mkLeg
  · rw [used_at, Operation.used_sub]
    exact PlacementClass.used_sub t.erase (fun i => (f i).erase) hf
  · intro u x e
    change ((Expression.sub _ _ (disjointUses_at hf p)).actOnField u).frame = _
    rw [Expression.sub_actOnField]
    let v (i : t.used) := ((f i).operation.op p).insertRaw (fun j => x ⟨_, i, j.prop⟩)
    exact (t.realizesFamily p).raw _ v fun i =>
      ((f i).realizesFamily p).raw u _ (fun j => e ⟨_, i, j.prop⟩)
  · intro u x e
    change (Expression.sub _ _ (disjointUses_at hf p)).actOnField u = _
    rw [Expression.sub_actOnField]
    let v (i : t.used) := ((f i).operation.op p).insert (fun j => x ⟨_, i, j.prop⟩)
    exact (t.realizesFamily p).act _ v fun i =>
      ((f i).realizesFamily p).act u _ (fun j => e ⟨_, i, j.prop⟩)
  · intro j hj d' hd'
    obtain ⟨l, d, hd, g, hg, rfl⟩ := (Expression.has_sub _ _ (disjointUses_at hf p) _ _).mp hd'
    obtain ⟨i, rfl, jm⟩ := Expression.used_bind (l := l) (j := j)
      (f := fun i => (f i).expressionAt p) ⟨g, hg⟩
    have jm' : j ∈ (f i).used := (f i).used_at p ▸ jm
    have hi : i ∈ t.used := by rw [← t.used_at p]; exact ⟨_,hd⟩
    refine (t.operation.leg_sub (fun i => (f i).operation) hf p hi jm').trans ?_
    rw [t.operation_leg _ _ hd, (f i).operation_leg p jm' hg]
    exact Leg.ext rfl (mul_one _) rfl

end ExpressionFamily

def Expression.operation (P : Topology.Prism) (t : Expression a b) :=
  (ExpressionFamily.const P t).operation

lemma Expression.operation_one (a : ι → BoundaryColor h) (l : Input h ι) (P : Topology.Prism) :
    (one a l).operation P = l.operation a P := by
  apply (ExpressionFamily.const P (one a l)).realizesFamily.unique
  intro p
  change Realizes (one a l) _
  refine ⟨?_, ?_, ?_, ?_, Input.gauge ..⟩
  · cases l
    · exact used_var ..
    · exact used_mark ..
  · intro u x e
    rw [one_actOnField]
    exact Input.raw a P l p u x e
  · intro u x e
    rw [one_actOnField]
    exact Input.act a P l p u x e
  · rintro ⟨i, hi⟩ g hg
    cases (Input.used ..).mp hi
    rw [embedding_unique hg (has_one ..)]
    rfl

lemma ExpressionFamily.operation_var (P : Topology.Prism) (a : ι → BoundaryColor h) (i) :
    (ExpressionFamily.var P a i).operation = Operation.var _ i :=
  Expression.operation_one a (.v i) P

def Placement.operation [Finite ι] (P : Topology.Prism) (v : Placement a b) :
    SpatialOperation P a b :=
  ⟨v.used, (PiecewiseActive.const (P := P) v.active).operationFamily⟩

lemma Placement.expression_operation [Finite ι] (P : Topology.Prism) (v : Placement a b) :
    v.expression.operation P = v.operation P :=
  (ExpressionFamily.const P v.expression).realizesFamily.unique
    (fun _ => Expression.realizes_placement _)

def realizeSpatial (h : PhaseMode) :
    IndexedSubstitution.Map (FamilyColor h) (ColorsOverPrism (allSignatures h)) (𝟭 _) where
  send _ c := c.boundaryColor.realizeSpatial _
  map _ := {
    term := ExpressionFamily.operation
    support _ := rfl
    variable_eq _ _ := ExpressionFamily.operation_var ..
    substitution t f hf _ := ExpressionFamily.operation_sub t f hf
  }
  nat _ := rfl

def project (h : PhaseMode) : TotalContext (FamilyColor h) ⥤ Index (allSignatures h) :=
  (realizeSpatial h).totalMap

lemma tight_project (h : PhaseMode) : PreservesSlots (project h) :=
  (realizeSpatial h).strictOnSlots.preservesSlots

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open _root_.CategoryTheory SpatialAlgebra
variable {P Q : Topology.Prism}

abbrev Configuration (b : BoundaryColor h) := DecoratedTangle b.background

namespace SmallModels

variable {b c : BoundaryColor h}

def sendAct (e : boundaryCode b = boundaryCode c) (x : Configuration b) : Configuration c :=
  (activePlacement e).op.insert (fun _ => x)

lemma sendAct_cancel (e : boundaryCode b = boundaryCode c) (x : Configuration b) :
    sendAct e.symm (sendAct e x) = x := by
  apply DecoratedTangle.ext
  suffices ∀ y, (sendAct e.symm (sendAct e x)).field
      (phaseChange e.symm (phaseChange e y)) = x.field y by
    funext y
    specialize this y
    rwa [phaseChange_symm e] at this
  intro y
  change (activePlacement e.symm).actOnField (fun _ => (activePlacement e).actOnField
      (fun _ => x.field)) ((((activePlacement e.symm).embeddings ()).ambient.f
        ((((activePlacement e).embeddings ()).ambient.f y)))) = _
  rw [CompatibleEmbeddings.actOnField_apply_embedding, CompatibleEmbeddings.actOnField_apply_embedding, send_comp]
  exact (send_germ _ localDiffeoAt_id (.of_forall (phaseChange_symm e)) _).trans (send_id ..)

end SmallModels

lemma Expression.provides (a : ι → BoundaryColor h) (x : Configuration b) :
    ∃ t : Expression a b, t.used = ∅ ∧ ∀ u, t.actOnField u = x.field := by
  rcases isEmpty_or_nonempty b.region.chamber.inside.X with he|hne
  · let L : InputLabels h ι :=
      ⟨Empty, Empty.elim, fun {i k} => isEmptyElim k⟩
    let p : LabeledPlacement a b L :=
      ⟨(fun i => Empty.elim i), fun {i} => isEmptyElim i, fun y => isEmptyElim (b.region.slot (y, 0))⟩
    exact ⟨ofPresentation p, eq_empty_iff_forall_notMem.mpr fun i h =>
      Empty.elim ((used_expose p).mp h).choose, fun _ => funext fun y => isEmptyElim y⟩
  let e := b.boundaryCode_smallColor.symm
  let g : LabeledConstant h :=
    ⟨b.smallColor, SmallModels.sendAct e x, hne.map (SmallModels.phaseChange e)⟩
  let p : LabeledPlacement a b (singleList (.mark g)) :=
    SmallModels.activePlacement e.symm
  refine ⟨ofPresentation p, eq_empty_iff_forall_notMem.mpr (fun i h => ?_), fun u => ?_⟩
  · obtain ⟨_, eq⟩ := (used_expose p).mp h
    cases eq
  rw [ofPresentation_actOnField]
  exact congrArg DecoratedTangle.field (SmallModels.sendAct_cancel e x)

namespace Expression

variable [IsEmpty ι]

/-- Solution of a nullary term. -/
def configuration (t : Expression a b) : Configuration b :=
  (t.op rfl).insert fun i => isEmptyElim i.val

lemma configuration_field (t : Expression a b) :
    t.configuration.field = t.actOnField 0 :=
  ((t.realizes_op rfl).act 0 (fun i => isEmptyElim i.val) (fun i => (isEmptyElim i.val :
          False).elim)).symm

lemma configuration_surj :
    Surjective (configuration (a := a) (b := b)) := by
  intro x
  obtain ⟨t, -, hh⟩ := provides a x
  exact ⟨t, DecoratedTangle.ext (t.configuration_field.trans (hh _))⟩

lemma configuration_minus (t : Expression a b) :
    (PhaseChange.minus.expression t).configuration = t.configuration.opposite := by
  apply DecoratedTangle.ext
  rw [configuration_field, minus_actOnField]
  exact t.configuration_field.symm

lemma operation_act (t : Expression a b) (p : P) (x) :
    ((t.operation P).op p).insert x = t.configuration :=
  congrArg (t.op rfl).insert (funext fun i => (isEmptyElim i.val : False).elim)

end Expression

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {h : PhaseMode} {ι κ : Type}

abbrev BoundaryColor.Flat (b : BoundaryColor h) :=
  b.boundaryData.sideLabels false = b.boundaryData.sideLabels true

namespace Placement
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {c : κ → BoundaryColor h}

def vac (a : ι → BoundaryColor h) (b : BoundaryColor h) (flat : b.Flat) : Placement a b where
  used := ∅
  active := {
    embeddings := fun i => i.prop.elim
    disjoint_ranges := fun {i} => i.prop.elim
    flow := fun y => by
      apply FiberLabels.consistent_const (x := labelField (b.boundaryData.sideLabels true) y)
      · rintro (_|_)
        · exact congrFun (congrArg labelField flat) y
        · rfl
      · exact fun l => l.i.prop.elim
  }

theorem vac_used (flat : b.Flat) : (vac a b flat).used = ∅ := rfl

theorem vac_eq (t : Placement a b) (flat : b.Flat) (h : t.used = ∅) :
    vac a b flat = t :=
  Placement.ext h.symm (fun _ hi => hi.elim)

theorem flat_of_empty (t : Placement a b) (h : t.used = ∅) : b.Flat := by
  have p :
      labelField (b.boundaryData.sideLabels false) = labelField
        (b.boundaryData.sideLabels true) := by
    funext y
    apply t.active.flow y none false none true
    apply Set.ext
    intro l
    exact (show (l.i.val ∈ (∅ : Set ι)) from (Set.ext_iff.mp h _).mp l.i.prop).elim
  exact PhasedPoints.ext (spot_ext (congrArg Field.frame p)) (congrArg Field.phase p)

theorem vac_disjointUses (ha : ∀ i, (a i).Flat) :
    disjointUses (fun i => vac c (a i) (ha i)) :=
  by intro _ _ _ h; exact h.elim

section
variable [Finite ι]

theorem sub_vac_used (t : Placement a b) (ha : ∀ i, (a i).Flat) :
    (t.sub (fun i => vac c (a i) (ha i)) (vac_disjointUses ha)).used = ∅ := by
  rw [used_sub]
  simp [vac_used]

theorem flat (t : Placement a b) (ha : ∀ i, (a i).Flat) : b.Flat :=
  flat_of_empty _ (sub_vac_used (c := a) t ha)

theorem sub_vac (t : Placement a b) (ha : ∀ i, (a i).Flat) :
    t.sub (fun i => vac c (a i) (ha i)) (vac_disjointUses ha) = vac c b (flat t ha) :=
  (vac_eq _ _ (sub_vac_used t ha)).symm

theorem expression_sub_vac [Finite κ] (t : Placement a b) (ha : ∀ i, (a i).Flat) (h) :
    t.expression.sub (fun i => (vac c (a i) (ha i)).expression) h =
      (vac c b (flat t ha)).expression := by
  rw [← expression_sub _ _ (vac_disjointUses ha), sub_vac]

theorem vac_actOnField (hb : b.Flat) (u) :
    (vac a b hb).active.actOnField u = b.region.baseline b.boundaryData.sideLabels := by
  let r := (vac a b hb).active
  have s : r.gapField = b.region.baseline b.boundaryData.sideLabels := by
    unfold CompatibleEmbeddings.gapField CollaredRegion.baseline
    apply congrArg _
    funext ⟨y, t⟩
    apply r.gapLabel_eq
    exact ⟨none, side t, Set.ext (fun l => l.i.prop.elim), rfl⟩
  rw [← s]; funext y
  apply r.actOnField_of_not_covered
  intro h
  obtain ⟨i, _⟩ := mem_iUnion.mp h
  exact i.prop

end

theorem vac_expression_field [IsEmpty ι] (hb : b.Flat) :
    (vac a b hb).expression.configuration.field = b.region.baseline b.boundaryData.sideLabels := by
  rw [Expression.configuration_field, Expression.expression_actOnField, vac_actOnField]

end Placement

end

end OAI.Geometry.Skein.Collar
