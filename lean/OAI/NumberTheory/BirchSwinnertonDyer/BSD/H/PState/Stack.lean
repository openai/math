module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Settlement

/-!
# Independent stacks

Repackaging a finite family of states on a label product grid.
In particular, potentials add.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales
namespace PState

private lemma markSum_finite {α : Type*} [DecidableEq I]
    (s : Finset I) (w : I → Multiset α) (f : α → Multiset α → ℝ) :
    markSum (∑ i ∈ s, w i) f =
      ∑ i ∈ s, markSum (w i) (fun a r => f a (r + ∑ j ∈ s.erase i, w j)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, markSum_add, Finset.sum_insert hi, ih, Finset.erase_insert hi]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have ne : i ≠ j := by rintro rfl; contradiction
    apply markSum_congr
    intro a r _
    rw [Finset.erase_insert_of_ne ne, Finset.sum_insert (by simp [hi]),
      add_left_comm]

/-- Product coordinates. -/
structure Rack (Λ : Type) {I : Type} (D : I → Type) where
  p : ∀ i, Λ → D i
  bij : Function.Bijective (fun l i => p i l)

namespace Rack
variable {D E : I → Type} (g : Rack Λ D)

def pi (D : I → Type) : Rack (∀ i, D i) D :=
  ⟨fun i l => l i,Function.bijective_id⟩

def equiv : Λ ≃ ∀ i, D i := Equiv.ofBijective _ g.bij

lemma surj [Nonempty Λ] (i : I) : Function.Surjective (g.p i) := by
  classical
  intro x
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  obtain ⟨l,h⟩ := g.bij.2 (Function.update (fun j => g.p j l₀) i x)
  exact ⟨l,by simpa using congrFun h i⟩

/-- Input port symbols combined. -/
def vec (f : ∀ i, D i → E i) (l : Λ) (i : I) : E i := f i (g.p i l)

lemma reads_vec (f : ∀ i, D i → E i) (i : I) :
    Reads (g.vec f) (f i ∘ g.p i) :=
  fun _ _ h => congrFun h i

lemma vec_reads {f : ∀ i, D i → E i} {z : Λ → A}
    (h : ∀ i, Reads z (f i ∘ g.p i)) : Reads z (g.vec f) :=
  fun _ _ e => funext fun i => h i _ _ e

variable [Fintype I]

def stack (W : ∀ i, Config F (D i)) : Config F Λ :=
  ∑ i, (W i).pull (g.p i)

def pile (S : ∀ i, PState F (D i)) : PState F Λ :=
  ∑ i, (S i).pull (g.p i)

section
variable (S T : ∀ i, PState F (D i))

lemma le_pile (i : I) : (S i).pull (g.p i) ≤ g.pile S :=
  Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)

lemma pile_add : g.pile (fun i => S i + T i) = g.pile S + g.pile T := by
  simp [pile,Finset.sum_add_distrib]

lemma eval_pile (s) : (g.pile S).eval s = g.stack fun i => (S i).eval s := by
  simp [pile,eval_sum,eval_pull,stack]

lemma face_pile (b) : (g.pile S).face b = g.pile fun i => (S i).face b := by
  simp [pile,face_sum,face_pull]

lemma shift_pile (u) : (g.pile S).shift u = g.pile fun i => (S i).shift u := by
  simp [pile,shift_sum,pull_shift]

lemma delay_pile (d) : (g.pile S).delay d = g.pile fun i => (S i).delay d := by
  simp [pile,delay_sum,pull_delay]

lemma supp_pile (J) : (g.pile S).Supp J ↔ ∀ i, (S i).Supp J := by
  simp [pile,supp_pull]

end

section
variable (W V : ∀ i, Config F (D i))

lemma le_stack (i : I) : (W i).pull (g.p i) ≤ g.stack W :=
  Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)

lemma stack_add : g.stack (fun i => W i + V i) = g.stack W + g.stack V := by
  simp [stack,Config.pull_add_config,Finset.sum_add_distrib]

lemma stack_join {W V U : ∀ i, Config F (D i)} (h : ∀ i, Config.Join (W i) (V i) (U i)) :
    Config.Join (g.stack W) (g.stack V) (g.stack U) :=
  .sum _ (fun i _ => (h i).pull _)

lemma held {W : ∀ i, Config F (D i)} {f : ∀ i, D i → E i} {x}
    (h : ∀ i, (W i).Holds x (f i)) : (g.stack W).Holds x (g.vec f) :=
  Config.holds_tuple (fun i => ((h i).pull _).mono (g.le_stack _ i))

end

lemma cut {S : ∀ i, PState F (D i)} {f : ∀ i, D i → E i} {b}
    (h : ∀ i, (S i).Cut b (f i)) : (g.pile S).Cut b (g.vec f) where
  front := by
    simp [pile,front_sum,fun i => (h i).front]
  holds s := by
    rw [face_pile, eval_pile]
    exact g.held fun i => (h i).holds _

lemma later {S : ∀ i, PState F (D i)} {f : ∀ i, D i → E i} {b}
    (h : ∀ i, (S i).Later b (f i)) : (g.pile S).Later b (g.vec f) :=
  .sum fun i _ => ((h i).pull _).mono le_rfl (g.reads_vec _ i)

private lemma sum_hit [DecidableEq I] {M : Type*} [AddCommMonoid M]
    (i : I) (f : I → M) {y : I → M} {x}
    (h : f i = x) (k : ∀ j ≠ i, f j = y j) :
    ∑ j, f j = x + ∑ j ∈ Finset.univ.erase i, y j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),h]
  exact congrArg _ (Finset.sum_congr rfl fun _ hj => k _ (Finset.mem_erase.mp hj).1)

variable [Finite Λ] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]

lemma price_stack (W : ∀ i, Config F (D i)) (c) :
    price c (g.stack W) = ∑ i, price c (W i) := by
  rw [← price_pi, ← price_equiv c _ g.equiv]
  simp only [Config.pull_sum, Config.pull_pull]
  rfl

lemma price_one [DecidableEq I] (W : ∀ i, Config F (D i))
    (i : I) (V : Config F (D i)) (c) :
    price c (V.pull (g.p i) + ∑ j ∈ Finset.univ.erase i, (W j).pull (g.p j)) =
      price c V + ∑ j ∈ Finset.univ.erase i, price c (W j) := by
  have e : g.stack (Function.update W i V) =
      V.pull (g.p i) + ∑ j ∈ Finset.univ.erase i, (W j).pull (g.p j) :=
    sum_hit i _ (by simp) (by intro j ne; rw [Function.update_of_ne ne])
  rw [← e,price_stack]
  exact sum_hit i _ (by simp) (by intro j ne; rw [Function.update_of_ne ne])

lemma diff_stack (W : ∀ i, Config F (D i))
    (i : I) (V : Config F (D i)) (c) :
    price c (g.stack W + V.pull (g.p i)) - price c (g.stack W) =
      price c (W i + V) - price c (W i) := by
  classical
  rw [stack, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    add_right_comm, ← Config.pull_add_config, price_one, price_one, add_sub_add_right_eq_sub]

variable (S : ∀ i, PState F (D i))

private lemma one_eval [DecidableEq I] (i : I) (T : PState F (D i)) (s c) :
    price c (eval (T.pull (g.p i) + ∑ j ∈ Finset.univ.erase i, (S j).pull (g.p j)) s) =
      price c (T.eval s) + ∑ j ∈ Finset.univ.erase i, price c ((S j).eval s) := by
  simp only [eval_add,eval_pull,eval_sum]
  exact g.price_one _ _ _ _

variable [Nonempty Λ]

private lemma tariff_one [DecidableEq I] (i : I) (T : PState F (D i)) (o : DynObs F (D i)) :
    (o.pull (g.p i)).tariff (T.pull (g.p i) + ∑ j ∈ Finset.univ.erase i, (S j).pull (g.p j)) =
      o.tariff T := by
  funext k
  refine tendsto_nhds_unique (DynObs.tends_diff ..)
    ((o.tends_diff T k).congr fun s => ?_)
  simp only [DynObs.diff,
    show (o.pull (g.p i)).change k = (o.change k).pull (g.p i) from rfl,
    ← Multiset.cons_add, ← pull_cons, one_eval, add_sub_add_right_eq_sub]
  rfl

lemma charge_pile : (g.pile S).charge = ∑ i, (S i).charge := by
  classical
  rw [charge,pile,markSum_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_def,markSum_map]
  refine markSum_congr (S i) (fun o W _ => ?_)
  rw [DynObs.charge, ← pull_def, tariff_one]
  rfl

lemma gap_pile (u) : (g.pile S).gap u = ∑ i, (S i).gap u := by
  refine tendsto_nhds_unique (tendsto_gap ..)
    ((tendsto_finsetSum _ fun i _ => (S i).tendsto_gap u).congr fun s => ?_)
  simp [deficit,eval_pile,price_stack,Finset.sum_sub_distrib]

lemma potential_pile : (g.pile S).potential = ∑ i, (S i).potential := by
  simp only [potential,charge_pile,gap_pile,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ => (S i).summable_gap)]

omit [Nonempty Λ] in
lemma tends_stack (W : ∀ i, Scales → Config F (D i)) (p : I → ℝ) (c)
    (h : ∀ i, Tendsto (fun s => price c (W i s) - price c ((S i).eval s)) stream (𝓝 (p i))) :
    Tendsto (fun s =>
      price c (g.stack fun i => W i s) - price c ((g.pile S).eval s)) stream (𝓝 (∑ i, p i)) := by
  refine (tendsto_finsetSum _ fun i _ => h i).congr (fun s => ?_)
  rw [eval_pile,price_stack,price_stack,Finset.sum_sub_distrib]

end Rack

/-! ## One main lane plus auxiliaries, or vice versa -/

/-- Two-family `D none=A`, `D (some i)=B`. -/
@[instance_reducible] def Sockets {I : Type} (A B : Type) : Option I → Type
  | none => A
  | some _ => B

instance [Finite A] [Finite B] (j : Option I) : Finite (Sockets A B j) := by
  cases j <;> unfold Sockets <;> infer_instance

instance [Nonempty A] [Nonempty B] (j : Option I) : Nonempty (Sockets A B j) := by
  cases j <;> unfold Sockets <;> infer_instance

namespace Sockets

@[instance_reducible]
def funcs (f : A → C) {D : Type} (g : I → B → D) :
    ∀ j : Option I, Sockets A B j → Sockets C D j
  | none => f
  | some i => g i

@[instance_reducible]
def states (S : PState F A) (T : I → PState F B) :
    ∀ j : Option I, PState F (Sockets A B j)
  | none => S
  | some i => T i

@[instance_reducible]
def cfg (S : Config F A) (T : I → Config F B) :
    ∀ j : Option I, Config F (Sockets A B j)
  | none => S
  | some i => T i

variable (A B) in
@[instance_reducible]
def pair : Rack (A × B) (Sockets (I := Unit) A B) where
  p
    | none => Prod.fst
    | some _ => Prod.snd
  bij := ⟨fun _ _ e => Prod.ext (congrFun e none) (congrFun e (some ())), fun f =>
    ⟨(f none,f (some ())), by funext i; cases i <;> rfl⟩⟩

lemma pile [Fintype I] (g : Rack Λ (Sockets (I := I) A B))
    (S : PState F A) (T : I → PState F B) :
    g.pile (states S T) = S.pull (g.p none) + ∑ i, (T i).pull (g.p (some i)) := by
  rw [Rack.pile,Fintype.sum_option]
  rfl

lemma pile_pair (S : PState F A) (T : PState F B) :
    (pair A B).pile (states S (fun _ => T)) =
      S.pull Prod.fst + T.pull Prod.snd := by
  rw [pile,Fintype.sum_unique]
  rfl

end Sockets

lemma potential_pair [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (S : PState F A) (T : PState F B) :
    potential (S.pull Prod.fst + T.pull Prod.snd) = S.potential + T.potential := by
  rw [← Sockets.pile_pair,Rack.potential_pile,Fintype.sum_option,Fintype.sum_unique]
  rfl

end PState
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
