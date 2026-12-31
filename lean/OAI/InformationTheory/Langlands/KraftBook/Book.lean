module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Books of seed requests

Packages finite families with binary Kraft costs, so that hierarchical
request-list arguments can be carried out concretely. Combinators for a
length-delimited table, branching, unary coding of an index.
-/

@[expose] public section

noncomputable section

namespace OAI.InformationTheory.Langlands

structure KraftBook (α : Type*) where
  Ix : Type
  [fin : Fintype Ix]
  gate : Ix → α
  cost : Ix → ℕ
  kraft : ∑ i, (1 / 2 : ℝ) ^ cost i ≤ 1

attribute [instance] KraftBook.fin

namespace KraftBook

variable {α β : Type*}

/-- All requests met. -/
def All (B : KraftBook α) (P : α → ℕ → Prop) : Prop :=
  ∀ i, P (B.gate i) (B.cost i)

variable {P : α → ℕ → Prop}

def one (x : α) : KraftBook α where
  Ix := Unit
  gate _ := x
  cost _ := 0
  kraft := by simp

def map (B : KraftBook α) (f : α → β) : KraftBook β :=
  { Ix := B.Ix, gate := f ∘ B.gate, cost := B.cost, kraft := B.kraft }

theorem All.one {x : α} (h : (KraftBook.one x).All P) : P x 0 := h ()

theorem All.map {B : KraftBook α} {f : α → β} {Q : β → ℕ → Prop}
    (h : (B.map f).All Q) : B.All (fun x => Q (f x)) := h

variable {ι : Type} [Fintype ι]

def branch (d : ι → ℕ) (hd : ∑ i, (1 / 2 : ℝ) ^ d i ≤ 1) (B : ι → KraftBook α) : KraftBook α where
  Ix := Σ i, (B i).Ix
  gate p := (B p.1).gate p.2
  cost p := d p.1 + (B p.1).cost p.2
  kraft := by
    rw [Fintype.sum_sigma]
    simp_rw [pow_add, ← Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (by positivity) (B i).kraft).trans hd

def table (n : ℕ) (hn : Fintype.card ι ≤ 2 ^ n) (B : ι → KraftBook α) : KraftBook α :=
  branch (fun _ => n) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow, mul_one_div]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ n), one_mul]
    exact_mod_cast hn) B

theorem All.branch {d : ι → ℕ} {hd} {B : ι → KraftBook α}
    (h : (KraftBook.branch d hd B).All P) (i : ι) :
    (B i).All (fun x c => P x (d i + c)) :=
  fun j => h ⟨i, j⟩

theorem All.table {n : ℕ} {hn} {B : ι → KraftBook α}
    (h : (KraftBook.table n hn B).All P) (i : ι) :
    (B i).All (fun x c => P x (n + c)) := h.branch i

def pair (B C : KraftBook α) : KraftBook α :=
  table 1 (ι := Bool) (by decide) (fun b => cond b C B)

theorem All.left {B C : KraftBook α} (h : (B.pair C).All P) :
    B.All (fun x c => P x (1 + c)) := h.table false

theorem All.right {B C : KraftBook α} (h : (B.pair C).All P) :
    C.All (fun x c => P x (1 + c)) := h.table true

theorem kraft_unary (n : ℕ) : ∑ i : Fin n, (1 / 2 : ℝ) ^ (i.val + 1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.val_zero, zero_add, pow_one, Fin.val_succ,
      (show ∀ k : ℕ, (1/2:ℝ) ^ (k+1+1) = _ from fun k => pow_succ _ (k+1)), ← Finset.sum_mul]
    linarith

def unary {n : ℕ} (B : Fin n → KraftBook α) : KraftBook α :=
  branch _ (kraft_unary n) B

theorem All.unary {n : ℕ} {B : Fin n → KraftBook α}
    (h : (KraftBook.unary B).All P) (i : Fin n) :
    (B i).All (fun x c => P x (i.val + 1 + c)) := h.branch i

end KraftBook
end OAI.InformationTheory.Langlands

