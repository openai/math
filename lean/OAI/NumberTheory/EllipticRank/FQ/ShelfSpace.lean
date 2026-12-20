module
public import OAI.NumberTheory.RankCircuits.NSA.Shelf
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA ShelfModel Cardinal
set_option synthInstance.maxSize 4096

/-- Small enough for a fixed alphabet. -/
def Space (n : ℕ) (α : Type) : Prop := #α ≤ #(Alphabet n)

namespace Space

variable {m n : ℕ} {α β : Type}

theorem mono' : Monotone (fun n => #(Alphabet n)) := by
  apply monotone_nat_of_le_succ
  intro i
  change #(Alphabet i) ≤ #(Set (Alphabet i))
  rw [mk_set]
  exact (cantor _).le

theorem infinite (n) : ℵ₀ ≤ #(Alphabet n) :=
  mk_nat ▸ mono' (Nat.zero_le n)

theorem mono (h : Space m α) (l : m ≤ n) : Space n α :=
  le_trans h (mono' l)

theorem countable [Countable α] : Space n α :=
  mk_le_aleph0.trans (infinite _)

theorem real_one : Space 1 ℝ := by
  show #ℝ ≤ #(Set ℕ)
  rw [mk_real,mk_set,mk_nat]
  exact le_rfl

theorem real : Space (n+1) ℝ := real_one.mono (by omega)

theorem sum (a : Space n α) (b : Space n β) : Space n (α ⊕ β) := by
  unfold Space
  rw [mk_sum, lift_id, lift_id]
  exact add_le_of_le (infinite _) a b

theorem prod (a : Space n α) (b : Space n β) : Space n (α × β) := by
  unfold Space
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le (infinite _) a b

theorem sigma (a : Space n α) {f : α → Type} (b : ∀ x, Space n (f x)) : Space n (Σ x, f x) := by
  unfold Space at *
  rw [mk_sigma]
  refine (sum_le_sum _ _ b).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le (infinite _) a le_rfl

theorem surj (f : α → β) (a : Space n α) (s : Function.Surjective f) : Space n β :=
  (mk_le_of_surjective s).trans a

theorem inj (f : α → β) (b : Space n β) (i : Function.Injective f) : Space n α :=
  (mk_le_of_injective i).trans b

theorem subtype (a : Space n α) {p : α → Prop} : Space n (Subtype p) :=
  inj _ a Subtype.val_injective

theorem list (a : Space n α) : Space n (List α) :=
  (mk_list_le_max _).trans (max_le (infinite _) a)

theorem multiset (a : Space n α) : Space n (Multiset α) :=
  surj (↑) a.list Quotient.mk_surjective

theorem set (a : Space n α) : Space (n+1) (Set α) := by
  show #(Set α) ≤ #(Set (Alphabet n))
  rw [mk_set,mk_set]
  exact power_le_power_left two_ne_zero a

theorem arrow (a : Space n α) (b : Space n β) : Space (n+1) (α → β) :=
  inj _ (a.prod b).set Function.graph_injective
