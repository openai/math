module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Balancing the row energies by a positive envelope

Iterate from the envelope. The contraction in log-ratio supremum norm is
quantitative, with constant M/(1+M), M = cap²∑ (coefficient energy).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

@[expose] public section

structure Setup (ι : Type) where
  s : Finset ι
  v : ι → ℝ
  c : ι → ℝ
  nn : ∀ i ∈ s, 0 ≤ c i
  W : ℝ → ℝ -- envelope logarithm
  cap : ℝ
  bounded : ∀ x, W x ≤ cap
  slope : ℝ
  mod : ∀ x y, W x - W y ≤ slope * |x-y|

structure Fixed {ι : Type} (S : Setup ι) (w : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  env : ∀ x, w x ≤ exp (S.W x)
  local_bound : ∀ x y, w x ≤ exp (S.slope * |x-y|) * w y
  balance : ∀ x, w x / exp (S.W x) + ∑ i ∈ S.s, S.c i * w x * w (S.v i - x) = 1

end

variable {ι : Type}
namespace Setup

variable (S : Setup ι)

private def M := exp S.cap ^ 2 * ∑ i ∈ S.s, S.c i

private def q := S.M / (1 + S.M)

private lemma M_nn : 0 ≤ S.M :=
  mul_nonneg (sq_nonneg _) (sum_nonneg S.nn)

private lemma q_lt : S.q < 1 := by
  have := S.M_nn
  exact (div_lt_one (by linarith)).mpr (by linarith)

private def cost (f : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ S.s, S.c i * exp (f (S.v i - x))

private lemma cost_nn (f x) : 0 ≤ S.cost f x :=
  sum_nonneg fun i hi => mul_nonneg (S.nn i hi) (exp_pos _).le

private lemma cost_le {f g : ℝ → ℝ} {x y D : ℝ}
    (h : ∀ v, f (v - x) - g (v - y) ≤ D) :
    S.cost f x ≤ S.cost g y * exp D := by
  unfold cost
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h (S.v i)])) (S.nn i hi)

private lemma budget {f : ℝ → ℝ} (h : f ≤ S.W) (x : ℝ) :
    exp (S.W x) * S.cost f x ≤ S.M := by
  unfold cost M
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm, mul_comm (_ ^ 2), sq]
  apply mul_le_mul_of_nonneg_left _ (S.nn i hi)
  exact mul_le_mul (exp_monotone (S.bounded x))
    (exp_monotone ((h _).trans (S.bounded _))) (exp_pos _).le (exp_pos _).le

private def step (f : ℝ → ℝ) (x : ℝ) :=
  -log (exp (-S.W x) + S.cost f x)

private lemma step_eq (f x) :
    exp (-S.step f x) = exp (-S.W x) + S.cost f x := by
  have := S.cost_nn f x
  rw [step,neg_neg,exp_log (by positivity)]

private lemma ratio (f x) :
    exp (S.W x - S.step f x) = 1 + exp (S.W x) * S.cost f x := by
  rw [sub_eq_add_neg, exp_add, S.step_eq, mul_add, ← exp_add, add_neg_cancel, exp_zero]

private lemma cap_step (f) : S.step f ≤ S.W := by
  intro x
  rw [← neg_le_neg_iff, ← exp_le_exp, S.step_eq]
  exact le_add_of_nonneg_right (S.cost_nn f x)

private lemma tangent {a D : ℝ} (ha : 0 ≤ a) (h : a ≤ S.M) (hD : 0 ≤ D) :
    1 + a ≤ (1 + a * exp (-D)) * exp (S.q * D) := calc
  _ ≤ S.q * D + 1 + a * ((-D + S.q * D) + 1) := by
    have hm := S.M_nn
    have hq : a ≤ (1 + a) * S.q := by
      rw [q, ← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hq hD]
  _ ≤ _ := by
    rw [add_mul, one_mul, mul_assoc, ← exp_add]
    exact add_le_add (add_one_le_exp _) (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha)

private lemma step_contract {f g : ℝ → ℝ} {D : ℝ} (hf : f ≤ S.W) (hD : 0 ≤ D)
    (h : ∀ x, f x - g x ≤ D) (x : ℝ) :
    S.step g x - S.step f x ≤ S.q * D := by
  suffices exp (S.W x - S.step f x) ≤ exp (S.W x - S.step g x + S.q * D) by
    rw [exp_le_exp] at this
    linarith
  rw [exp_add, S.ratio, S.ratio]
  refine (S.tangent (mul_nonneg (exp_pos _).le (S.cost_nn f x)) (S.budget hf x) hD).trans ?_
  rw [mul_assoc _ _ (exp (-D)), exp_neg, ← div_eq_mul_inv]
  gcongr
  rw [div_le_iff₀ (exp_pos _)]
  exact S.cost_le (fun _ => h _)

private def seq : ℕ → ℝ → ℝ
  | 0 => S.W
  | n+1 => S.step (seq n)

private lemma cap_seq (n) : S.seq n ≤ S.W := by
  cases n with
  | zero => rw [seq]
  | succ n => rw [seq]; exact S.cap_step _

private lemma mod_seq (n) (x y) :
    S.seq n x - S.seq n y ≤ S.slope * |x-y| := by
  induction n generalizing x y with
  | zero => exact S.mod x y
  | succ n ih =>
    rw [seq]
    suffices exp (-S.step (S.seq n) y) ≤ exp (-S.step (S.seq n) x + S.slope * |x-y|) by
      rw [exp_le_exp] at this; linarith
    rw [exp_add, S.step_eq, S.step_eq, add_mul]
    apply add_le_add
    · rw [← exp_add, exp_le_exp]; linarith [S.mod x y]
    · exact S.cost_le fun v => by simpa using ih (v-y) (v-x)

private lemma fast (n : ℕ) (x : ℝ) :
    |S.seq n x - S.seq (n+1) x| ≤ S.M * S.q^n := by
  induction n generalizing x with
  | zero =>
    change |S.W x - S.step S.W x| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (S.cap_step S.W x)), pow_zero, mul_one]
    have := add_one_le_exp (S.W x - S.step S.W x)
    rw [S.ratio] at this
    linarith [S.budget le_rfl x]
  | succ n ih =>
    have nn := S.M_nn
    have nq : 0 ≤ S.q := by unfold q; positivity
    have nn' : 0 ≤ S.M * S.q^n := by positivity
    rw [pow_succ, ← mul_assoc, mul_comm _ S.q, abs_sub_le_iff]
    exact ⟨S.step_contract (S.cap_seq _) nn' (fun y => (abs_sub_le_iff.mp (ih y)).2) x,
      S.step_contract (S.cap_seq _) nn' (fun y => (abs_sub_le_iff.mp (ih y)).1) x⟩

public lemma fixed : ∃ w, Fixed S w := by
  choose f lim using fun x => cauchySeq_tendsto_of_complete (u := fun n => S.seq n x)
    (cauchySeq_of_le_geometric S.q S.M S.q_lt (fun n => by rw [dist_eq]; exact S.fast n x))
  refine ⟨fun x => exp (f x), fun x => exp_pos _,
    fun x => exp_monotone (le_of_tendsto' (lim x) (fun n => S.cap_seq n x)), ?_, ?_⟩
  · intro x y
    rw [← exp_add, exp_le_exp, ← sub_le_iff_le_add]
    exact le_of_tendsto' ((lim x).sub (lim y)) (fun n => S.mod_seq n x y)
  intro x
  have lhs := ((lim x).comp (tendsto_add_atTop_nat 1)).neg.rexp
  have rhs : Tendsto (fun n => exp (-S.W x) + S.cost (S.seq n) x)
      atTop (𝓝 (exp (-S.W x) + S.cost f x)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (lim _).rexp)

  have eq := tendsto_nhds_unique_of_eventuallyEq lhs rhs (.of_forall fun n => S.step_eq (S.seq n) x)
  calc
    _ = exp (f x) * (exp (-S.W x) + S.cost f x) := by
      rw [mul_add, exp_neg, ← div_eq_mul_inv, cost, mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
    _ = 1 := by rw [← eq, ← exp_add, add_neg_cancel, exp_zero]

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
