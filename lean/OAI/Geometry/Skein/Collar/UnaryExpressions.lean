import OAI.Geometry.Skein.Collar.SpatialRealization
import OAI.Geometry.Skein.SpatialAlgebra.Restriction

/-!
An expression using a single input determines a unary chamber placement and recovers the action of
its embedding.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle

variable {h : PhaseMode}

structure UnaryExpression (a b : BoundaryColor h) where
  expression : Expression ctx⟦a⟧.color b
  uses : expression.used = univ

variable {a b : BoundaryColor h}

namespace UnaryExpression

variable (t : UnaryExpression a b)

def operation :
    Operation (fun i => vertex (ctx⟦a⟧.color i).background) (vertex b.background) :=
  t.expression.operation Topology.Prism.unit

lemma mem_zero : (0 : Fin 1) ∈ t.expression.used := by
  rw [t.uses]; trivial

lemma isUnary :
    ∃ f : SpatialAlgebra.Unary (vertex a.background) (vertex b.background),
      f.atInput (fun i => vertex (ctx⟦a⟧.color i).background) (0 : Fin 1) = t.operation :=
  Operation.exists_unary t.operation (0 : Fin 1)
    ((show t.operation.used = univ from t.uses).trans
     (eq_univ_of_forall fun i => Subsingleton.elim (α := Fin 1) i 0).symm)

def unary : SpatialAlgebra.Unary (vertex a.background) (vertex b.background) :=
  t.isUnary.choose

lemma load_unary :
    t.unary.atInput (fun i => vertex (ctx⟦a⟧.color i).background) (0 : Fin 1) = t.operation :=
  t.isUnary.choose_spec

lemma realizes :
    Expression.Realizes t.expression ((t.unary.atInput (fun i => vertex (ctx⟦a⟧.color i).background)
      (0 : Fin 1)).op Topology.Prism.unit.point) := by
  rw [t.load_unary]
  exact Expression.realizes_op _ rfl

lemma leg (g) (hg : t.expression.HasLeg (.v (0 : Fin 1)) g) :
    (t.unary.op Topology.Prism.unit.point).placements () = g.ambient ∧
      (t.unary.op Topology.Prism.unit.point).gauges = 1 := by
  let i := Unary.mem_atInput (u := fun i => vertex (ctx⟦a⟧.color i).background) (0 : Fin 1) t.unary
  change (t.unary.legAt _).embedding = _ ∧ _
  constructor
  · rw [← t.unary.leg_atInput (u := fun i => vertex (ctx⟦a⟧.color i).background) (0 : Fin 1)]
    exact t.realizes.leg ⟨_, i⟩ g hg
  · funext ⟨⟩
    change (t.unary.legAt _).gauge = 1
    rw [← t.unary.leg_atInput (u := fun i => vertex (ctx⟦a⟧.color i).background) (0 : Fin 1)]
    exact congrFun t.realizes.gauge ⟨_, i⟩

lemma gauge : (t.unary.op Topology.Prism.unit.point).gauges = 1 :=
  let ⟨_, hg⟩ := t.mem_zero
  (t.leg _ hg).2

def uno : UnaryOp a.site b.site :=
  asPhasedUnary _ _ (t.unary.op Topology.Prism.unit.point) t.gauge

lemma uno_e (g) (hg : t.expression.HasLeg (.v (0 : Fin 1)) g) :
    t.uno.embedding = g.ambient :=
  (t.leg _ hg).1

lemma uno_unary : vertexUnary (phasedUnary t.uno) = t.unary :=
  OperationFamily.ext (fun p => by
    rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
    exact phasedUnary_asPhasedUnary ..) (funext fun _ => funext fun _ => rfl)

lemma uno_raw (x : a.site.site.obj) (u : ∀ i, (ctx⟦a⟧.color i).Fields)
    (e : (u (0 : Fin 1)).frame = x.w) :
    (t.uno.underlying.obj x).w = (t.expression.actOnField u).frame :=
  Eq.symm <| t.realizes.raw u (fun i =>
    (Fin.cases (motive := fun i => Undecorated (ctx⟦a⟧.color i).background) x (fun j => Fin.elim0 j)) i.val)
    (fun ⟨i, _⟩ => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; exact e)

lemma uno_act (x : EnhancedSewing.PhasedTangle a.site) (u : ∀ i, (ctx⟦a⟧.color i).Fields)
    (e : u (0 : Fin 1) = (decoratedTangle x).field) :
    (decoratedTangle (t.uno.obj x)).field = t.expression.actOnField u := by
  have aux (x : DecoratedTangle a.background) (e : u (0 : Fin 1) = x.field) :
      ((t.unary.op Topology.Prism.unit.point).insert (fun _ => x)).field = t.expression.actOnField u :=
    Eq.symm <| t.realizes.act u (fun i =>
      (Fin.cases (motive := fun i => DecoratedTangle (ctx⟦a⟧.color i).background) x (fun j => Fin.elim0 j)) i.val)
      (fun ⟨i, _⟩ => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; exact e)
  rw [← aux _ e]
  rw [← t.uno_unary]
  rfl

end UnaryExpression

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar.UnaryExpression

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle

variable {h : PhaseMode} {a b : BoundaryColor h}

open Expression FramedFamily

private def geometricLabels (x : a.Fields) : ∀ i, (ctx⟦a⟧.color i).Fields :=
  Fin.cases (motive := fun i => (ctx⟦a⟧.color i).Fields) x (fun i => Fin.elim0 i)

lemma uno_activePlacement (t : UnaryExpression a b) (r : ActivePlacement (fun _ : Unit => a) b)
    (e : t.expression.legs = {⟨.v (0 : Fin 1), r.embeddings ()⟩}) :
    phasedUnary t.uno = r.op := by
  have p (x : a.Fields) :
      t.expression.actOnField (geometricLabels x) = r.actOnField (fun _ => x) := by
    let s : LabeledPlacement ctx⟦a⟧.color b (singleList (.v (0 : Fin 1))) := r
    have : t.expression = ofPresentation s := by
      apply Expression.ext
      rw [e]
      exact Set.ext fun _ => ⟨fun e => ⟨(), e.symm⟩, by rintro ⟨⟨⟩, rfl⟩; rfl⟩
    rw [this, ofPresentation_actOnField]
    rfl
  refine Insertion.ext ?_ rfl ?_ ?_
  · rintro ⟨⟩
    exact congrArg Manifold.Collars.OrientedEmbedding.f (t.uno_e (r.embeddings ()) (by unfold HasLeg; rw [e]; rfl))
  · funext x
    apply tangle_ext
    rw [CompatibleEmbeddings.op_raw_w]
    exact (t.uno_raw _ (geometricLabels (makeField (x ()).w 1)) rfl).trans
      (congrArg Field.frame (p _))
  · funext x
    apply DecoratedTangle.ext
    exact (t.uno_act (basedTangle _ (x ())) (geometricLabels (x ()).field) rfl).trans (p _)

lemma uno_compatibleEmbeddings (t : UnaryExpression a b) (p : UnaryEmbedding a b)
    (e : t.expression.legs = {⟨.v (0 : Fin 1), p.toEmbedding⟩}) :
    phasedUnary t.uno = p.compatibleEmbeddings.op :=
  t.uno_activePlacement p.compatibleEmbeddings e

lemma uno_placement (t : UnaryExpression a b) (p : UnaryEmbedding a b)
    (s : Placement ctx⟦a⟧.color b) (e : t.expression = s.expression)
    (m : (0 : Fin 1) ∈ s.used) (he : s.leg m = p.toEmbedding) :
    phasedUnary t.uno = p.compatibleEmbeddings.op := by
  apply t.uno_compatibleEmbeddings
  rw [e, ← he]
  ext x
  constructor
  · rintro ⟨⟨i, mi⟩, rfl⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    rfl
  · rintro rfl
    exact s.has m

end

end OAI.Geometry.Skein.Collar.UnaryExpression
