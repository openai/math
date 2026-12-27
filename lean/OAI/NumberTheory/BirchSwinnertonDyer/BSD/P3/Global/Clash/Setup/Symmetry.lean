module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Clash.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Shifts.Shifts


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

open scoped BigOperators
open Real

namespace Clash.Setup

universe d v
variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {t : Stats C} {D : Clash.{d,v} σ t} {n i : ℕ}
variable (p : D.Setup)

open Shifts

def shifts (n : ℕ) : List (p.Phase n) := digits _ _ _

abbrev Coin (n) := Tree.Path (p.shifts n).length

def levels := Fintype.card D.T.d * p.l

lemma depth : (p.shifts n).length = n * p.levels := by
  rw [shifts, Shifts.depth, Fintype.card_fin,mul_assoc]
  rfl

def gap (n : ℕ) := (p.ε*n + √n)/(p.a*n)
def decay (n : ℕ) := t.e D.U.quot * exp (-(p.a^2)*n)
def fee (n : ℕ) :=
  p.H + (1+ (p.levels : ℝ)) * Run.rent n

namespace Run

variable {p} (r : p.Run n)

/-- Source, target, quotient roots. -/
def S (m) (x : p.Coin n) := eval (fun g => r.src g m) (p.shifts n) x 0
def T (j : p.Index i) (m) (x : p.Coin n) := eval (fun g => r.tgt j g m) (p.shifts n) x 0
def Q (j : p.Index i) (m) (x : p.Coin n) := eval (fun g => r.out j g m) (p.shifts n) x 0

lemma action (a) (ha : r.Move i a) (m x) :
    ∃ j : p.Index i, a.diagonal.sends r.c (r.S m x) (r.T j m x) := by
  obtain ⟨j,v,h⟩ := ha
  refine ⟨j,?_⟩
  have e : eval (fun g => r.tgt j g m) (p.shifts n) x (0+v) = r.T j m x :=
    invariant _ _ _
  rw [← e]
  unfold S eval
  refine Tree.rel (a.diagonal.sends r.c) a.diagonal.inf a.diagonal.sup (fun y => ?_) x
  simp only [Function.comp_apply, move]
  exact h _ _

lemma descend (j : p.Index i) (m x) :
    (straight D.U.proj).sends r.c (r.T j m x) (r.Q j m x) := by
  unfold T Q eval
  exact Tree.rel ((straight D.U.proj).sends r.c) (straight D.U.proj).inf (straight D.U.proj).sup
    (fun _ => r.projects j _ m) x

variable {m : ℕ}

lemma S_bound (hm : (m:ℝ) ≤ p.a*n/2) :
    𝔼 x, (r.c.n - t.r.size (r.S (r.first+m) x)) ≤ r.c.n * p.gap n := by
  rw [Finset.expect_sub_distrib]
  unfold S eval
  rw [Tree.mean t.r.size, ← Finset.expect_sub_distrib]
  · exact Finset.expect_le Finset.univ_nonempty (fun _ _ => r.source _ hm)
  · exact (t.fin _).size_modular

lemma Q_bound (j : p.Index i) (hm : (m:ℝ) ≤ p.a*n/2) :
    𝔼 x, t.e.size (r.Q j (r.first+m) x) ≤ r.c.n * p.decay n := by
  unfold Q eval
  rw [Tree.mean _ (D.fin.tray _).size_modular]
  exact Finset.expect_le Finset.univ_nonempty (fun _ _ => r.target j _ hm)

/-- Source thresholds at a node. -/
def node (s : List (p.Phase n)) (g) (x : Tree.Path s.length) (m) :=
  eval (fun h => r.src h m) s x g

variable {s : List (p.Phase n)}

lemma interlace (g) (x : Tree.Path s.length) (u : p.Phase n) (hs : simple u) (m) :
    r.node s g x (m+1) ≤ r.node s g x m ⊓ r.node s (g+u) x m := by
  unfold node eval
  refine le_inf (Tree.mono (fun _ => Stair.step ..) _) (Tree.mono (fun _ => ?_) _)
  obtain ⟨i,hi⟩ := hs
  simp only [Function.comp_apply,move]
  exact r.braid i _ _ (fun y e => by rw [Pi.add_apply,hi y e,add_zero]) m

def total (s : List (p.Phase n)) (g x) := D.total r.c n (r.node s g x)

lemma combine (u) (hu : simple u) (g) (x : Tree.Path s.length) :
    r.total (u::s) g (Tree.cons false x) + r.total (u::s) g (Tree.cons true x) ≤
      r.total s g x + r.total s (g+u) x + r.c.n * rent n := by
  have e : r.node (u::s) g (Tree.cons false x) = r.node s g x ⊓ r.node s (g+u) x := by
    funext
    exact split ..
  have e' : r.node (u::s) g (Tree.cons true x) = r.node s g x ⊔ r.node s (g+u) x := by
    funext
    exact split ..
  unfold total
  rw [e,e',← rent_log r.pos]
  exact D.total_pair _ n (log_nn r.pos) _ _ (r.interlace g x u hu)

lemma height_node (g) (hs : ∀ u ∈ s, simple u) :
    𝔼 x, r.total s g x ≤ r.c.n * (n * (p.H + rent n) + s.length * rent n) := by
  induction s generalizing g with
  | nil =>
    erw [Tree.start (r.total [] g),List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    exact r.height_bound g
  | cons u s ih =>
    erw [Tree.average (n := s.length) (r.total (u::s) g)]
    refine (div_le_div_of_nonneg_right (Finset.expect_le_expect
      (fun x _ => r.combine u (hs _ (by simp)) g x)) (by norm_num)).trans ?_
    simp only [Finset.expect_add_distrib,Fintype.expect_const,List.length_cons,Nat.cast_add,
      Nat.cast_one]
    have k v := ih v (fun _ e => hs _ (List.mem_cons_of_mem _ e))
    linarith only [k g,k (g+u),mul_nonneg (Nat.cast_nonneg (α := ℝ) r.c.n)
      (show 0 ≤ rent n from add_nonneg zero_le_one (log_nn r.pos))]

def bill (m x) := D.h.cost (r.c.rows _) (r.S (r.first+m) x)

lemma budget (hm : (m:ℝ) ≤ p.a*n/2) :
    ∑ j ∈ Finset.range (m+1), 𝔼 x, r.bill j x ≤ r.c.n * (n * p.fee n) := by
  rw [← Finset.expect_sum_comm]
  refine le_trans ?_ ((r.height_node (s := p.shifts n) 0 simple_digits).trans_eq ?_)
  · apply Finset.expect_le_expect
    intro x _
    exact Stair.band_le (fun j => D.h.cost _ (r.S j x))
      (fun j => D.h.cost_nonneg _ _) r.first_pos (Nat.succ_le_succ (r.room' hm))
  · rw [p.depth,fee,Nat.cast_mul]
    ring

end Run
end Clash.Setup
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
