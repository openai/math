import OAI.Geometry.Skein.Collar.SpatialRealization
import OAI.Geometry.Skein.SpatialAlgebra.BinaryAction

/-!
An expression using both inputs determines a binary placement with the prescribed action on chamber
labels.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set
open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle

variable {h : PhaseMode}

structure BinaryExpression (a b c : BoundaryColor h) where
  expression : Expression ctx⟦a, b⟧.color c
  uses : expression.used = univ

namespace BinaryExpression

abbrev includePair {v : Fin 2 → Sort*} (a : v 0) (b : v 1) (i : Fin 2) : v i :=
  Fin.cases a (Fin.cases b (fun i => Fin.elim0 i)) i

variable (a b : BoundaryColor h)

abbrev fin (i : Fin 2) := vertex (ctx⟦a, b⟧.color i).background

abbrev bool (i : Bool) := vertex (paired a.site b.site i)

def boolInputs : (i : Bool) → Operation (fin a b) (bool a b i) :=
  both (Operation.var _ 0) (Operation.var _ 1)

def finInputs : (i : Fin 2) → Operation (bool a b) (fin a b i) :=
  includePair (Operation.var _ false) (Operation.var _ true)

lemma in_disjointUses : DisjointUses (boolInputs a b) := by
  rintro (_|_) (_|_) j hj hk
  · rfl
  · exact absurd ((show j = 0 from hj).symm.trans (show j = 1 from hk)) (by decide)
  · exact absurd ((show j = 1 from hj).symm.trans (show j = 0 from hk)) (by decide)
  · rfl

lemma out_disjointUses : DisjointUses (finInputs a b) := by
  intro i k j hj hk
  fin_cases i <;> fin_cases k
  · rfl
  · exact absurd ((show j = false from hj).symm.trans (show j = true from hk)) (by decide)
  · exact absurd ((show j = true from hj).symm.trans (show j = false from hk)) (by decide)
  · rfl

lemma out_in :
    (fun i => (finInputs a b i).sub _ (in_disjointUses a b)) = Operation.var (fin a b) := by
  funext i; fin_cases i
  · exact Operation.var_sub false _ (in_disjointUses a b)
  · exact Operation.var_sub true _ (in_disjointUses a b)

variable {a b} {c : BoundaryColor h}

lemma reseat (z : Operation (fin a b) (vertex c.background)) :
    (z.sub _ (out_disjointUses a b)).sub _ (in_disjointUses a b) = z := by
  rw [z.sub_sub _ _ _ _ (by rw [out_in]; exact disjointUses_var _)]
  simp only [out_in]
  exact z.sub_var

variable (t : BinaryExpression a b c)

def operation : Operation (fin a b) (vertex c.background) :=
  t.expression.operation Topology.Prism.unit

lemma isOperationFamily :
    ∃ f : OperationFamily (bool a b) (vertex c.background),
      f.total.sub _ (in_disjointUses a b) = t.operation := by
  have h : t.operation.used = univ := t.uses
  have un : (t.operation.sub _ (out_disjointUses a b)).used = univ := by
    rw [Operation.used_sub, h]
    apply eq_univ_of_forall
    rintro (_|_)
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
  obtain ⟨f, hf⟩ := Operation.exists_operationFamily _ un
  refine ⟨f, ?_⟩
  change f.total = _ at hf
  rw [hf]
  exact reseat t.operation

def operationFamily : OperationFamily (bool a b) (vertex c.background) :=
  t.isOperationFamily.choose

lemma operationFamily_operation :
    t.operationFamily.total.sub _ (in_disjointUses a b) = t.operation :=
  t.isOperationFamily.choose_spec

lemma realizes :
    Expression.Realizes t.expression ((t.operationFamily.total.sub _ (in_disjointUses a b)).op
        Topology.Prism.unit.point) := by
  rw [t.operationFamily_operation]
  exact Expression.realizes_op _ rfl

lemma operation_leg (i : Fin 2) (g) (hg : t.expression.HasLeg (.v i) g)
    (k : i ∈ (t.operationFamily.total.sub _ (in_disjointUses a b)).used) :
    (t.operationFamily.total.sub _ (in_disjointUses a b)).leg Topology.Prism.unit.point k =
      toLeg g :=
  Leg.ext (t.realizes.leg ⟨_, k⟩ g hg)
    (congrFun t.realizes.gauge ⟨_, k⟩) rfl

lemma leg_0 (g) (hg : t.expression.HasLeg (.v (0 : Fin 2)) g) :
    t.operationFamily.leg Topology.Prism.unit.point false = toLeg g := by
  have hi : false ∈ t.operationFamily.total.used := t.operationFamily.used_total ▸ mem_univ _
  have hr : (0 : Fin 2) ∈ (boolInputs a b false).used := rfl
  have h := t.operationFamily.total.leg_sub _ (in_disjointUses a b) Topology.Prism.unit.point hi hr
  rw [t.operation_leg _ g hg, OperationFamily.leg_total] at h
  exact (h.trans (Leg.id_seq _)).symm

lemma leg_1 (g) (hg : t.expression.HasLeg (.v (1 : Fin 2)) g) :
    t.operationFamily.leg Topology.Prism.unit.point true = toLeg g := by
  have hi : true ∈ t.operationFamily.total.used := t.operationFamily.used_total ▸ mem_univ _
  have hr : (1 : Fin 2) ∈ (boolInputs a b true).used := rfl
  have h := t.operationFamily.total.leg_sub _ (in_disjointUses a b) Topology.Prism.unit.point hi hr
  rw [t.operation_leg _ g hg, OperationFamily.leg_total] at h
  exact (h.trans (Leg.id_seq _)).symm

lemma gauge : (t.operationFamily.op Topology.Prism.unit.point).gauges = 1 := by
  funext i; cases i
  · obtain ⟨_, hg⟩ := show (0 : Fin 2) ∈ t.expression.used from t.uses ▸ mem_univ _
    exact congrArg Leg.gauge (t.leg_0 _ hg)
  · obtain ⟨_, hg⟩ := show (1 : Fin 2) ∈ t.expression.used from t.uses ▸ mem_univ _
    exact congrArg Leg.gauge (t.leg_1 _ hg)

def two : BinaryOp a.site b.site c.site :=
  asPhasedBinary _ _ _ (t.operationFamily.op Topology.Prism.unit.point) t.gauge

lemma two_l (g) (hg : t.expression.HasLeg (.v (0 : Fin 2)) g) :
    t.two.leftEmbedding = g.ambient :=
  congrArg Leg.embedding (t.leg_0 g hg)

lemma two_r (g) (hg : t.expression.HasLeg (.v (1 : Fin 2)) g) :
    t.two.rightEmbedding = g.ambient :=
  congrArg Leg.embedding (t.leg_1 g hg)

lemma two_operationFamily : binaryAtVertex (phasedBinary t.two) = t.operationFamily :=
  OperationFamily.ext (fun p => by
    rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
    exact phasedBinary_asPhasedBinary ..) (funext fun _ => funext fun _ => rfl)

lemma operationFamily_raw (x : ∀ i, Undecorated (ctx⟦a, b⟧.color i).background)
    (u : ∀ i, (ctx⟦a, b⟧.color i).Fields) (e : ∀ i, (u i).frame = (x i).w) :
    ((t.operationFamily.op Topology.Prism.unit.point).insertRaw (both (x (0 : Fin 2))
          (x (1 : Fin 2)))).w =
      (t.expression.actOnField u).frame := by
  let k (i : Bool) : Undecorated ((bool a b i).signature Topology.Prism.unit.point) :=
    ((boolInputs a b i).op Topology.Prism.unit.point).insertRaw (fun j => x j.val)
  rw [show both (x (0 : Fin 2)) (x (1 : Fin 2)) = k from funext (both rfl rfl)]
  exact (t.realizes.raw u (fun i => x i.val) (fun i => e i.val)).symm

lemma operationFamily_act (x : ∀ i, DecoratedTangle (ctx⟦a, b⟧.color i).background)
    (u : ∀ i, (ctx⟦a, b⟧.color i).Fields) (e : ∀ i, u i = (x i).field) :
    ((t.operationFamily.op Topology.Prism.unit.point).insert (both (x (0 : Fin 2))
          (x (1 : Fin 2)))).field =
      t.expression.actOnField u := by
  let k (i : Bool) : DecoratedTangle ((bool a b i).signature Topology.Prism.unit.point) :=
    ((boolInputs a b i).op Topology.Prism.unit.point).insert (fun j => x j.val)
  rw [show both (x (0 : Fin 2)) (x (1 : Fin 2)) = k from funext (both rfl rfl)]
  exact (t.realizes.act u (fun i => x i.val) (fun i => e i.val)).symm

lemma two_raw (x : a.site.site.obj) (y : b.site.site.obj)
    (u : ∀ i, (ctx⟦a, b⟧.color i).Fields)
    (e : (u (0 : Fin 2)).frame = x.w) (f : (u (1 : Fin 2)).frame = y.w) :
    (t.two.underlying.obj x y).w = (t.expression.actOnField u).frame := by
  have h := t.operationFamily_raw (includePair x y) u (includePair e f)
  rw [← two_operationFamily] at h
  exact h

lemma two_act (x : EnhancedSewing.PhasedTangle a.site) (y : EnhancedSewing.PhasedTangle b.site)
    (u : ∀ i, (ctx⟦a, b⟧.color i).Fields)
    (e : u (0 : Fin 2) = (decoratedTangle x).field) (f : u (1 : Fin 2) =
        (decoratedTangle y).field) :
    (decoratedTangle (t.two.obj x y)).field = t.expression.actOnField u := by
  have h :=
    t.operationFamily_act (includePair (decoratedTangle x) (decoratedTangle y)) u (includePair e f)
  rw [← two_operationFamily] at h
  exact h

end BinaryExpression

end

end OAI.Geometry.Skein.Collar
