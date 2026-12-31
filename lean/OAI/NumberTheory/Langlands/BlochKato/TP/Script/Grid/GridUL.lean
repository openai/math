module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.NumberTheory.Langlands.CatLimit
public import Mathlib.Algebra.Ring.Pi
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Ultralimit of grids

Exact diagrams with a fixed index poset, all vertices acceptable for the UL plan.
`Grid.ul`, `Grid.ulActor`.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
noncomputable section

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] {P : Type} [Nonempty P]

section

variable [SemilatticeSup P] (U : UFrame I) (g : ∀ i, Grid (C i) P)

@[expose] def Reaches (a : ∀ i, (g i).Actor) : Prop :=
  ∀ p, ∃ q, ∀ᶠ i in U.f, (a i).Sends p q

variable {U g} {a b : ∀ i, (g i).Actor}

theorem Reaches.zero : Reaches U g 0 :=
  fun p => ⟨p, .of_forall fun _ => .zero⟩

theorem Reaches.one : Reaches U g 1 :=
  fun p => ⟨p, .of_forall fun _ => .one⟩

theorem Reaches.neg (h : Reaches U g a) : Reaches U g (-a) :=
  fun p => (h p).imp fun _ e => e.mono fun _ x => x.neg

theorem Reaches.add (h : Reaches U g a) (k : Reaches U g b) : Reaches U g (a+b) := by
  intro p
  obtain ⟨q,e⟩ := h p
  obtain ⟨r,d⟩ := k p
  exact ⟨q ⊔ r, (e.and d).mono fun _ x =>
    (x.1.mono le_sup_left).add (x.2.mono le_sup_right)⟩

theorem Reaches.mul (h : Reaches U g a) (k : Reaches U g b) : Reaches U g (a*b) := by
  intro p
  obtain ⟨q,d⟩ := k p
  obtain ⟨r,e⟩ := h q
  exact ⟨r, (e.and d).mono fun _ x => x.1.mul x.2⟩

variable (U g)

@[expose] def reaching : Subring (∀ i, (g i).Actor) where
  carrier := {a | Reaches U g a}
  zero_mem' := Reaches.zero
  one_mem' := Reaches.one
  add_mem' := Reaches.add
  neg_mem' := Reaches.neg
  mul_mem' := Reaches.mul

end

variable {U : UFrame I} [Serre.Available.{0}] (L : ULPlan U C)

section

variable [SemilatticeSup P] (g : ∀ i, Grid (C i) P)
  (ok : ∀ p, L.ok (fun i => (g i).obj p))

@[expose, instance_reducible] def ul : Grid L.cat P where
  obj p := L.obj _ (ok p)
  inc h := L.map _ _ (fun i => (g i).inc h)
  monic _ := by exact L.map_monic _ _ (.of_forall fun i => (g i).monic _)
  trans h k := by
    rw [← L.map_seq]
    exact L.map_congr _ _ (fun i => (g i).trans h k)

theorem ul_inc {p q} (h : p ≤ q) :
    (ul L g ok).inc h = L.map _ _ (fun i => (g i).inc h) := rfl

omit [Serre.Available] in
private theorem ae_play (a : ∀ i, (g i).Actor) {p q}
    (h : ∀ᶠ i in U.f, (a i).Sends p q) :
    ∃ f : ∀ i, Mor ((g i).obj p) ((g i).obj q), ∀ᶠ i in U.f, (a i).Plays (f i) := by
  classical
  refine ⟨fun i => if t : (a i).Sends p q then t.mor else 0, ?_⟩
  filter_upwards [h] with i hi
  simpa only [dite_eq_left hi] using hi.plays

private def ulScore : Score (reaching U g) (ul L g ok) where
  edge a p q f :=
    ∃ j : ∀ i, Mor ((g i).obj p) ((g i).obj q),
      (∀ᶠ i in U.f, (a.val i).Plays (j i)) ∧ f = L.map _ _ j
  total a p := by
    obtain ⟨q,h⟩ := a.property p
    obtain ⟨j,e⟩ := ae_play g a.val h
    exact ⟨q,_,j,e,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨j,h,rfl⟩ ⟨k,d,rfl⟩
    exact L.map_congr_ae _ _ ((h.and d).mono fun _ x => x.1.unique x.2)
  inc h := ⟨_, .of_forall fun _ => .inc h, rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨j,h,rfl⟩ ⟨k,d,rfl⟩
    exact ⟨_, (h.and d).mono (fun _ x => x.1.add x.2), (L.map_add ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨j,h,rfl⟩ ⟨k,d,rfl⟩
    exact ⟨_, (h.and d).mono (fun _ x => x.1.mul x.2), (L.map_seq ..).symm⟩

def ulAction : reaching U g →+* (ul L g ok).Actor :=
  (ulScore L g ok).play

@[expose] def ulActor (a) (ha : Reaches U g a) :=
  ulAction L g ok ⟨a,ha⟩

@[simp] theorem ulActor_zero : ulActor L g ok 0 .zero = 0 :=
  (ulAction L g ok).map_zero

@[simp] theorem ulActor_one : ulActor L g ok 1 .one = 1 :=
  (ulAction L g ok).map_one

variable {a b : ∀ i, (g i).Actor} (ha : Reaches U g a) (hb : Reaches U g b)

theorem ulActor_add :
    ulActor L g ok (a+b) (ha.add hb) = ulActor L g ok a ha + ulActor L g ok b hb :=
  (ulAction L g ok).map_add ⟨a,ha⟩ ⟨b,hb⟩

theorem ulActor_mul :
    ulActor L g ok (a*b) (ha.mul hb) = ulActor L g ok a ha * ulActor L g ok b hb :=
  (ulAction L g ok).map_mul ⟨a,ha⟩ ⟨b,hb⟩

theorem ulActor_neg :
    ulActor L g ok (-a) ha.neg = -ulActor L g ok a ha :=
  map_neg (ulAction L g ok) ⟨a,ha⟩

theorem ulActor_plays {p q} (j : ∀ i, Mor ((g i).obj p) ((g i).obj q))
    (e : ∀ᶠ i in U.f, (a i).Plays (j i)) :
    (ulActor L g ok a ha).Plays (p := p) (q := q) (L.map _ _ j) :=
  (ulScore L g ok).plays ⟨_,e,rfl⟩

theorem ulActor_sends {p q} (e : ∀ᶠ i in U.f, (a i).Sends p q) :
    (ulActor L g ok a ha).Sends p q := by
  obtain ⟨j,h⟩ := ae_play g a e
  exact (ulActor_plays L g ok ha j h).sends

theorem ulActor_congr (e : ∀ᶠ i in U.f, a i = b i) :
    ulActor L g ok a ha = ulActor L g ok b hb := by
  apply Actor.ext_plays
  intro p
  obtain ⟨q,d⟩ := ha p
  obtain ⟨j,h⟩ := ae_play g a d
  refine ⟨q,_,ulActor_plays L g ok ha j h, ulActor_plays _ _ _ hb j ?_⟩
  filter_upwards [e,h] with i hi hi'
  exact hi ▸ hi'

theorem ulActor_commute (e : ∀ᶠ i in U.f, Commute (a i) (b i)) :
    Commute (ulActor L g ok a ha) (ulActor L g ok b hb) := by
  rw [Commute, SemiconjBy, ← ulActor_mul, ← ulActor_mul]
  exact ulActor_congr _ _ _ _ _ e

variable {R : Type*} [Semiring R] (f : ∀ i, R →+* (g i).Actor)
  (k : ∀ x, Reaches U g (fun i => f i x))

@[expose] def ulHom (k : ∀ x, Reaches U g (fun i => f i x)) :
    R →+* (ul L g ok).Actor :=
  (ulAction L g ok).comp {
    toFun x := ⟨_,k x⟩
    map_zero' := Subtype.ext <| funext fun i => (f i).map_zero
    map_one' := Subtype.ext <| funext fun i => (f i).map_one
    map_add' _ _ := Subtype.ext <| funext fun i => (f i).map_add _ _
    map_mul' _ _ := Subtype.ext <| funext fun i => (f i).map_mul _ _
  }

theorem ulHom_apply (x) :
    ulHom L g ok f k x = ulActor L g ok (fun i => f i x) (k x) := rfl

end

theorem ul_meet [Lattice P] (g : ∀ i, Grid (C i) P) (ok)
    (h : ∀ i, (g i).Meet) : (ul L g ok).Meet := by
  rw [meet_iff]
  intro p q r ep eq
  rw [ul_inc, ul_inc, ul_inc, ← L.sub_range, ← L.sub_range, ← L.sub_range, ← L.sub_inf]
  exact L.sub_congr _ (fun i => (h i).range_inf ep eq)

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
