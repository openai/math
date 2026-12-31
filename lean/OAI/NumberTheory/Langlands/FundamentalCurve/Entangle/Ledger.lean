module

public import OAI.NumberTheory.Langlands.FlagChain.FlagFlatten
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-! Elementary books at a grade. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {n} (G : FlagChain L n)

variable {E : Type*} [AddCommGroup E]

def part (d : L → E) (i : Fin n) (x : G.Cell i) : E :=
  d x.val - d (G.lo i)

def dom (p : L → Prop) (i : Fin n) (x : G.Cell i) : Prop :=
  p x.val

def All (p : L → Prop) := ∀ i, p (G.cut i)

def ticket (x y : L) := rk (y ⊓ x)

variable [Module ℝ E]

def avg (d : L → E) (i : Fin n) : E :=
  (G.mass i)⁻¹ • (d (G.hi i) - d (G.lo i))

def gram (d f : L → ℝ) :=
  ∑ i, G.mass i * (avg G d i * avg G f i)

lemma avg_add (d f : L → E) (i) :
    avg G (d+f) i = avg G d i + avg G f i := by
  unfold avg
  rw [←smul_add, Pi.add_apply, Pi.add_apply]
  rw [add_sub_add_comm]

lemma avg_smul (d : L → E) (a : ℝ) (i) :
    avg G (a • d) i = a • avg G d i := by
  unfold avg
  rw [Pi.smul_apply, Pi.smul_apply, ←smul_sub, smul_comm]

lemma mass_avg (d : L → E) (i) :
    G.mass i • avg G d i = d (G.hi i) - d (G.lo i) := by
  rcases (G.le i).eq_or_lt with h|h
  · simp [avg,h]
  · rw [avg, smul_smul, mul_inv_cancel₀ (G.mass_pos.mpr h).ne', one_smul]

lemma mul_avg (d : L → ℝ) (i) :
    G.mass i * avg G d i = d (G.hi i) - d (G.lo i) :=
  mass_avg ..

lemma sum_avg (d : L → E) :
    ∑ i, G.mass i • avg G d i = d ⊤ - d ⊥ := by
  simp_rw [mass_avg, G.sum_sub]

lemma gram_nonneg (d) : 0 ≤ gram G d d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G.mass_nonneg i) (mul_self_nonneg _)

lemma gram_sym (d f) : gram G d f = gram G f d := by simp [gram,mul_comm]

lemma gram_add (a b c) : gram G a (b+c) = gram G a b + gram G a c := by
  simp [gram, avg_add, mul_add, Finset.sum_add_distrib]

lemma add_gram (a b c) : gram G (a+b) c = gram G a c + gram G b c := by
  rw [gram_sym, gram_add, gram_sym G c, gram_sym G c]

lemma gram_smul (a b) (s : ℝ) : gram G a (s • b) = s * gram G a b := by
  simp [gram, avg_smul, Finset.mul_sum, mul_left_comm _ s]

lemma smul_gram (a b) (s : ℝ) : gram G (s • a) b = s * gram G a b := by
  rw [gram_sym, gram_smul, gram_sym]

variable {m : Fin n → ℕ} (F : ∀ i, FlagChain (G.Cell i) (m i))

variable [CutOK L]
lemma avg_flatten (d : L → E) (i) (j : Fin (m i)) :
    avg (G.flatten F) d (finSigmaFinEquiv ⟨i,j⟩) =
      avg (F i) (part G d i) j := by
  simp [avg, part]

lemma gram_flatten (d f) :
    gram (G.flatten F) d f =
      ∑ i, gram (F i) (part G d i) (part G f i) := by
  unfold gram
  rw [FlagChain.sum_finSigma]
  simp [avg_flatten]

def deviation (d : L → E) (i : Fin n) (j : Fin (m i)) :=
  avg (F i) (part G d i) j - avg G d i


lemma sum_deviation (d : L → E) (i) :
    ∑ j, (F i).mass j • deviation G F d i j = 0 := by
  simp only [deviation, smul_sub, Finset.sum_sub_distrib, sum_avg,
    ←Finset.sum_smul, (F i).sum_mass, G.rk_top_cell, mass_avg G]
  simp [part]

lemma covariance (d f) (i) :
    gram (F i) (part G d i) (part G f i) - G.mass i * (avg G d i * avg G f i) =
      ∑ j, (F i).mass j * (deviation G F d i j * deviation G F f i j) := by
  let a := avg G d i
  let b := avg G f i
  have h (j) : let t := (F i).mass j
      t * (avg (F i) (part G d i) j * avg (F i) (part G f i) j) =
      t * (deviation G F d i j * deviation G F f i j) +
      t • deviation G F d i j * b + a * (t • deviation G F f i j) +
      t * (a*b) := by
    dsimp [deviation, a,b, smul_eq_mul]
    ring
  unfold gram
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ←Finset.sum_mul, ←Finset.mul_sum, ←Finset.sum_mul,
    sum_deviation, sum_deviation, zero_mul, mul_zero, (F i).sum_mass, G.rk_top_cell]
  simp [a,b]

lemma gram_difference (d f) :
    gram (G.flatten F) d f - gram G d f =
      ∑ i, ∑ j, (F i).mass j * (deviation G F d i j * deviation G F f i j) := by
  rw [gram_flatten, gram.eq_def G, ←Finset.sum_sub_distrib]
  simp_rw [covariance]

lemma gram_le (d) : gram G d d ≤ gram (G.flatten F) d d := by
  rw [←sub_nonneg, gram_difference]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg ((F i).mass_nonneg j) (mul_self_nonneg _)
