module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk.Logic.Design
public import OAI.NumberTheory.Langlands.Digit.OrdinaryAPI
public import OAI.NumberTheory.Langlands.ScaleReplica
public import OAI.NumberTheory.Langlands.EN.EmitterCore
public import OAI.NumberTheory.Langlands.EN.Em.Pair
import OAI.NumberTheory.Langlands.Digit.Scale.Sandwich
import OAI.NumberTheory.Langlands.Digit.DAExact
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Two semantics for subquotients

* Step logic. Subpredicate on (representatives of) lattices means
  literal internal inclusion stepwise (after common subdivision, on
  half-open cells). All model lattices of our ordinary digit predicates.
  We also show explicitly that any step graph between model
  subquotients fits.
* Local logic. Full emitter predicates on the indicated digit labels,
  with subpredicate meaning emission.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk

open Function EN Digit
variable {o : OrdFrame} {p : Nat.Primes}

open Filter Meters
attribute [local instance] Block.pp

def lattices (o : OrdFrame) (p : Nat.Primes) [Digit.API] : Logic o p where
  P A := {u : OShell p (fun i => A.seq i) // o.digitScale.Model u}
  sub u v := ∀ᶠ i in o.U.f, ∀ r ∈ slit p, u.val i r ≤ v.val i r
  fee {A} u := (o.digit p A.toReplica).cost u.val
  ref A t := ⟨o.digitScale.rounded t (o.digit p A.toReplica).std,
    Scale.Model.rounded Scale.model_std _⟩
  shift t u := ⟨o.digitScale.rounded t u.val, Scale.Model.rounded u.property _⟩
  box u v := ⟨u.val.direct v.val, Scale.Model.direct u.property v.property⟩
  sec j u := ⟨u.val.restrict j.add, Scale.Model.restrict u.property (.of_forall j.inj)⟩
  proj j u := ⟨u.val.project j.trim, Scale.Model.project u.property (.of_forall j.onto)⟩

namespace Jig
variable {A X B : Block o p} (j : Jig A X B)

def lift (i) (b) := (j.onto i b).choose

def flag : ALab.Flag A.obj X.obj B.obj where
  i := A.hom X.toReplica j.add
  p := X.hom B.toReplica j.trim
  σ := ⟨_,(B.reps_raw X.toReplica j.lift).isMap⟩
  injective := by
    rintro x y
    obtain ⟨x,rfl⟩ := A.surjective_cls x
    obtain ⟨y,rfl⟩ := A.surjective_cls y
    rw [Replica.hom_cls, Replica.hom_cls, A.cls_eq_iff, X.cls_eq_iff]
    exact fun h => h.mono fun i e => j.inj i e
  exact' x := by
    constructor
    · obtain ⟨x,rfl⟩ := X.surjective_cls x
      rw [Replica.hom_cls, ← B.cls_zero, B.cls_eq_iff]
      intro e
      let y i := Classical.epsilon fun a => j.add i a = x i
      refine ⟨A.cls y, ?_⟩
      rw [Replica.hom_cls, X.cls_eq_iff]
      exact e.mono fun i hi => Classical.epsilon_spec ((j.exact i _).mp hi)
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := A.surjective_cls x
      rw [Replica.hom_cls, Replica.hom_cls, ← B.cls_zero, B.cls_eq_iff]
      exact .of_forall fun i => (j.exact i _).mpr ⟨_,rfl⟩
  sec q := by
    obtain ⟨q,rfl⟩ := B.surjective_cls q
    change (X.hom B.toReplica j.trim) (B.raw X.toReplica j.lift _) = _
    rw [Replica.raw_cls, Replica.hom_cls, B.cls_eq_iff]
    exact .of_forall fun i => (j.onto i _).choose_spec
end Jig

def predicates (p : Nat.Primes) (G : Geo o.kit) [EmCore G] : Logic o p where
  P A := Em G A.obj
  sub x y := y ≤ x
  fee x := lon x.state
  ref A := Em.c G A.obj
  shift t x := x.translate t
  box x y := x.pair y
  sec j x := x.ker j.flag
  proj j x := x.quot j.flag

def Displays [Digit.API] {G : Geo o.kit} [EmCore G]
    (M : OrdinaryModel o p G) : Prop :=
  ∃ m : (lattices o p).Reader (predicates p G), m.Exact ∧
    ∀ (A : Block o p) (x : (lattices o p).P A),
      Em.state (m.map x) = M.read A.toReplica x.val


/-! #### Side obligation: all step graphs are in scope -/

private theorem glue {R M N P : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (e : Exact f g) (S : Submodule R N)
    (h : (S.comap f).FG) (k : (S.map g).FG) :
    S.FG := by
  apply Submodule.fg_of_fg_map_of_fg_inf_ker g k
  rw [e.linearMap_ker_eq, inf_comm, ← Submodule.map_comap_eq]
  exact h.map _

variable [Digit.API] {A B : Block o p}
local notation "L" => lattices o p

lemma all_graphs (X : (L).Pair A) (Y : (L).Pair B)
    (r : OShell p (fun i => (A.prod B).seq i))
    (step : ∀ᶠ i in o.U.f, StepOn (r i) (slit p))
    (lo : ∀ᶠ i in o.U.f, ∀ t ∈ slit p, ((L).box X.den Y.den).val i t ≤ r i t)
    (hi : ∀ᶠ i in o.U.f, ∀ t ∈ slit p, r i t ≤ ((L).box X.num Y.num).val i t)
    (total : ∀ᶠ i in o.U.f, ∀ t ∈ slit p,
      r.project (first A B).trim i t = X.num.val i t)
    (single : ∀ᶠ i in o.U.f, ∀ t ∈ slit p,
      r.restrict (first A B).add i t = Y.den.val i t) :
    ∃ s, (L).Graph X Y s ∧ s.val = r := by
  have v := Scale.valid_step ((L).box X.den Y.den).property.valid
    ((L).box X.num Y.num).property.valid (W := r)
    ((step.and (lo.and hi)).mono fun _ h => ⟨h.1, fun t ht => ⟨h.2.1 t ht,h.2.2 t ht⟩⟩)
  have m : o.digitScale.Model r := by
    refine ⟨v,?_⟩
    filter_upwards [step, v.eventually, total, single, X.num.property.fg, Y.den.property.fg]
      with i a b c d g h
    refine ⟨a, fun _ => b.isLat, fun t ht => glue
      (DA.loc_exact p ((first A B).exact i)) _ ?_ ?_⟩
    · change (r.restrict (first A B).add i t).FG
      rw [d t ht]; exact h.fg ht
    · change (r.project (first A B).trim i t).FG
      rw [c t ht]; exact g.fg ht
  exact ⟨⟨r,m⟩, ⟨lo, hi,
    ⟨total.mono fun _ e t h => (e t h).le,total.mono fun _ e t h => (e t h).ge⟩,
    ⟨single.mono fun _ e t h => (e t h).le,single.mono fun _ e t h => (e t h).ge⟩⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk
