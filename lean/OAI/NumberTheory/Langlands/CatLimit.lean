module

public import OAI.NumberTheory.Langlands.ULPlan.Seq
public import OAI.NumberTheory.Langlands.SerreLength
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.Serre.Quo.QLinear

/-!
# Measured ultralimit of abelian categories

For `P : ULPlan U C`, the admissible-sequence category `P.Seq` is now
quotiented by the sequences of zero limiting mass.

* `P.cat` the resulting category. We use the standard interface
  assumption `[Serre.Available]`.
* `P.q` the exact quotient functor, `P.repr` its inverse on objects.
* For `X : P.cat`, `X.rep i` is its raw representative object at `i`.
* `P.obj x h` object built from a sequence, `P.map X Y f`
  arrow from a sequence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

/-- Serre subcategory to be killed at the limit. -/
def negligible : Serre P.Seq := P.seqLength.serre

theorem negligible_null (X : P.Seq) :
    P.negligible.null X ↔ P.seqLength X = 0 := .rfl

variable [Serre.Available.{max u v}]

/-- A choice of Serre quotient for this plan (opaque to simplify defeq tests). -/
opaque quo : P.negligible.Quo := P.negligible.quo

/-- Measured ultralimit category. -/
@[instance_reducible]
def cat : Ac := P.quo.cat

instance : Abel P.cat := inferInstanceAs (Abel P.quo.cat)

instance [∀ i, QLinear (C i)] : QLinear P.cat :=
  inferInstanceAs (QLinear P.quo.cat)

/-- Quotient functor from admissible sequences. -/
@[instance_reducible]
def q : AF P.Seq P.cat := P.quo.F

theorem q_exact : P.q.Exact := P.quo.exact

/-- Definitional inverse to `P.q` on objects. -/
@[instance_reducible]
def repr : P.cat → P.Seq := P.quo.repr

@[simp] theorem q_repr (X : P.cat) : P.q (P.repr X) = X := rfl
@[simp] theorem repr_q (X : P.Seq) : P.repr (P.q X) = X := rfl

/-- Raw representative. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.Ac.Obj.rep {P : ULPlan U C} (X : P.cat) (i : I) : C i :=
  P.eval i (P.repr X)

theorem ok_rep (X : P.cat) : P.ok (fun i => X.rep i) :=
  P.ok_eval ..

@[simp] theorem rep_q (X : P.Seq) (i : I) : (P.q X).rep i = P.eval i X := rfl

@[simp] theorem eval_repr (X : P.cat) (i : I) : P.eval i (P.repr X) = X.rep i := rfl

@[simp] theorem rep_zero (i : I) : (0 : P.cat).rep i = 0 := rfl

@[simp] theorem rep_bip (X Y : P.cat) (i : I) :
    (bip X Y).rep i = bip (X.rep i) (Y.rep i) := rfl

/-- Limit object. -/
@[instance_reducible]
def obj (x : ∀ i, C i) (h : P.ok x) : P.cat := P.q (P.seqObj x h)

@[simp] theorem rep_obj (x : ∀ i, C i) (h : P.ok x) (i : I) :
    (P.obj x h).rep i = x i := rfl

theorem obj_ext {X Y : P.cat} (h : ∀ i, X.rep i = Y.rep i) : X = Y :=
  congrArg P.q.obj (P.seqExt (X := P.repr X) (Y := P.repr Y) h)

/-- Raw sequence arrow between chosen representatives. -/
def raw (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    Mor (P.repr X) (P.repr Y) :=
  P.seqMor _ _ f

@[simp] theorem eval_raw (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) (i : I) :
    (P.eval i).map (P.raw X Y f) = f i := rfl

/-- Pass a sequence of arrows to the limit. Unlike for objects, not necessarily
every arrow in the limit is of this form. -/
def map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) : Mor X Y :=
  P.q.map (P.raw X Y f)

theorem q_map_raw (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.q.map (P.raw X Y f) = P.map X Y f := rfl

theorem map_eval {X Y : P.Seq} (f : Mor X Y) :
    P.map (P.q X) (P.q Y) (fun i => (P.eval i).map f) = P.q.map f := rfl

omit [Serre.Available] in
theorem vanishes : ∀ X, P.negligible.null X → P.seqLength X = 0 :=
  fun _ => id

instance : EMeasured P.cat where
  elen := P.quo.length P.seqLength P.vanishes
  faithful := P.quo.length_faithful P.seqLength P.vanishes (fun _ => id)

theorem elen_eq (X : P.cat) :
    elen P.cat X = P.mass (fun i => X.rep i) := rfl

theorem tendsto_elen (X : P.cat) :
    Tendsto (fun i => P.weight i (X.rep i)) U.f (𝓝 (elen P.cat X)) :=
  P.tendsto_mass _

variable [P.FiniteMass]

theorem elen_ne_top (X : P.cat) : elen P.cat X ≠ ⊤ :=
  P.mass_ne_top (P.ok_rep X)

instance : Measured P.cat where
  len := (elen P.cat).toReal P.elen_ne_top
  faithful := (elen_faithful P.cat).toReal _

theorem len_eq (X : P.cat) : len P.cat X = (elen P.cat X).toReal := rfl

theorem en_len : (len P.cat).en = elen P.cat :=
  (elen P.cat).en_toReal P.elen_ne_top

theorem ofReal_len (X : P.cat) : ENNReal.ofReal (len P.cat X) = elen P.cat X :=
  ENNReal.ofReal_toReal (P.elen_ne_top X)

theorem tendsto_real (X : P.cat) :
    Tendsto (fun i => (P.weight i (X.rep i)).toReal) U.f (𝓝 (len P.cat X)) :=
  (ENNReal.tendsto_toReal (P.elen_ne_top X)).comp (P.tendsto_elen X)

end OAI.NumberTheory.Langlands.ULPlan
