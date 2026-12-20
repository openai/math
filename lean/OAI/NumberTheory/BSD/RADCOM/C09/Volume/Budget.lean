module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Edges
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Uniform dimension-free width budget
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

variable {ι κ : Type}

def budget (k : ι → ℝ) := Real.exp (∑ᶠ i, (k i - 1))

lemma budget_pos (k : ι → ℝ) : 0 < budget k := Real.exp_pos _

lemma budget_nonneg (k : ι → ℝ) : 0 ≤ budget k := (budget_pos k).le

lemma budget_eq [Fintype ι] (k : ι → ℝ) :
    budget k = Real.exp (∑ i, (k i - 1)) := by rw [budget, finsum_eq_sum_of_fintype]

lemma budget_add [Fintype ι] (k l : ι → ℝ) :
    budget (k + l) = budget k * Real.exp (∑ i, l i) := by
  rw [budget_eq, budget_eq, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_sub_right_comm _ _ _

lemma le_budget [Fintype ι] (k : ι → ℝ) :
    (∏ i, max (k i) 0) ≤ budget k := by
  rw [budget_eq, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) fun i _ => ?_
  refine max_le ?_ (Real.exp_pos _).le
  simpa using Real.add_one_le_exp (k i - 1)

@[simp] lemma budget_one : budget (1 : ι → ℝ) = 1 := by simp [budget]

lemma sum_verase {M : Type*} [AddCommMonoid M] [Fintype ι] (i : ι) (f : ι → M)
    [Fintype {j // j ≠ i}] :
    (∑ j : {j // j ≠ i}, f j) + f i = ∑ j, f j := by
  classical
  rw [add_comm]
  convert (Fintype.sum_eq_add_sum_compl i f).symm using 1
  congr 1
  exact (Finset.sum_subtype _ (fun _ => by simp) f).symm

variable [Finite ι] [Finite κ]

lemma budget_mono {k l : ι → ℝ} (h : k ≤ l) : budget k ≤ budget l := by
  let := Fintype.ofFinite ι
  rw [budget_eq, budget_eq, Real.exp_le_exp]
  exact Finset.sum_le_sum fun i _ => sub_le_sub_right (h i) 1

lemma budget_reindex (k : ι → ℝ) (f : κ ≃ ι) : budget (k ∘ f) = budget k := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [budget_eq, budget_eq, ← Equiv.sum_comp f (fun i => k i - 1)]
  rfl

@[simp] lemma budget_sum (k : ι → ℝ) (l : κ → ℝ) :
    budget (Sum.elim k l) = budget k * budget l := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [budget_eq, Fintype.sum_sum_type, Real.exp_add]
  rfl

@[simp] lemma budget_vaug (k : ι → ℝ) (t : ℝ) :
    budget (vaug k t) = budget k * Real.exp (t - 1) := by
  rw [vaug, budget_sum]
  simp [budget_eq]

lemma budget_verase (k : ι → ℝ) (i : ι) :
    budget (verase k i) = budget k * Real.exp (1 - k i) := by
  classical
  let := Fintype.ofFinite ι
  rw [budget_eq, budget_eq, ← Real.exp_add, ← sum_verase i (fun j => k j - 1)]
  simp only [verase_apply, add_assoc, sub_add_sub_cancel, sub_self, add_zero]

lemma budget_verase_le {k : ι → ℝ} {i : ι} (h : 0 ≤ k i) :
    budget (verase k i) ≤ budget k * Real.exp 1 := by
  rw [budget_verase]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ h)) (budget_nonneg _)

@[simp] lemma budget_add_atOne (k : ι → ℝ) (i : ι) (s : ℝ) :
    budget (k + atOne i s) = budget k * Real.exp s := by
  classical
  let := Fintype.ofFinite ι
  simp [budget_add, atOne]

@[fun_prop] lemma continuous_budget : Continuous (budget (ι := ι)) := by
  let := Fintype.ofFinite ι
  simp_rw [show budget (ι := ι) = _ from funext budget_eq]
  fun_prop

end OAI.NumberTheory.BSD.RADCOM.C09
