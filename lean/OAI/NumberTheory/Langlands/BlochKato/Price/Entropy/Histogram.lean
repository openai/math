module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Histograms and polynomial-factor amplification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Filter Topology

structure Histogram (I : Type) [Fintype I] (n : ℕ) where
  qty : I → ℕ
  total : ∑ i, qty i = n

namespace Histogram

variable {I : Type} [Fintype I] {n : ℕ} (h : Histogram I n)

def code (i : I) : Fin (n + 1) :=
  ⟨h.qty i, Nat.lt_succ_of_le ((Finset.single_le_sum
    (f := h.qty) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h.total)⟩

lemma code_inj : Function.Injective (code (I := I) (n := n)) := by
  rintro ⟨q, p⟩ ⟨r, s⟩ eq
  have : q = r := funext fun i => congrArg Fin.val (congrFun eq i)
  cases this; rfl

instance : Fintype (Histogram I n) := by
  classical
  exact Fintype.ofInjective _ code_inj

lemma count : Fintype.card (Histogram I n) ≤ (n + 1) ^ Fintype.card I := by
  classical
  simpa using Fintype.card_le_of_injective _ (code_inj (I := I) (n := n))

open scoped Classical

def nil : Histogram I 0 := ⟨fun _ => 0, by simp⟩

def push (i : I) : Histogram I (n + 1) where
  qty j := h.qty j + if i = j then 1 else 0
  total := by simp [Finset.sum_add_distrib, h.total]

variable {M : Type} [CommMonoid M]

def eval (x : I → M) := ∏ i, x i ^ h.qty i

lemma eval_nil (x : I → M) : nil.eval x = 1 := by simp [eval, nil]
lemma eval_push (x : I → M) (i) : (h.push i).eval x = h.eval x * x i := by
  simp only [eval, push, pow_add, Finset.prod_mul_distrib]
  simp
lemma eval_map {N : Type} [CommMonoid N] (f : M →* N) (x : I → M) :
    f (h.eval x) = h.eval (fun i => f (x i)) := by simp [eval]
lemma eval_scale (x : I → ℝ) (c : ℝ) : h.eval (c • x) = c ^ n * h.eval x := by
  simp [eval, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.total]

@[fun_prop] lemma continuous_eval : Continuous (fun x : I → ℝ => h.eval x) := by
  unfold eval; fun_prop
lemma eval_nn {x : I → ℝ} (hx : 0 ≤ x) : 0 ≤ h.eval x :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _
lemma eval_mono {x y : I → ℝ} (hx : 0 ≤ x) (le : x ≤ y) : h.eval x ≤ h.eval y :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hx i) _)
    (fun i _ => pow_le_pow_left₀ (hx i) (le i) _)

end Histogram

lemma separate (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ n : ℕ, 0 < n ∧ ((n : ℝ) + 1) ^ m * x ^ n < y ^ n := by
  have hy := hx.trans_lt h
  have l := (tendsto_pow_const_mul_const_pow_of_lt_one m
    (div_nonneg hx hy.le) ((div_lt_one hy).mpr h)).const_mul (2 ^ m)
  rw [mul_zero] at l
  obtain ⟨n, nn, lt⟩ :=
    ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds zero_lt_one))).exists
  change (2 : ℝ) ^ m * ((n : ℝ) ^ m * (x / y) ^ n) < 1 at lt
  rw [← mul_assoc, ← mul_pow, div_pow, ← mul_div_assoc, div_lt_one (pow_pos hy _)] at lt
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast nn
  exact ⟨n, nn, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_nonneg hx n)) lt⟩

lemma amplify (m : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ ((n : ℝ) + 1) ^ m * y ^ n) : x ≤ y := by
  by_contra! lt
  obtain ⟨n, nn, l⟩ := separate m hy lt
  exact l.not_ge (h n nn)

lemma continuous_of_amplify {X : Type*} [TopologicalSpace X] (m : ℕ) {f : X → ℝ}
    (nn : ∀ x, 0 ≤ f x)
    (h : ∀ n : ℕ, 0 < n → ∃ p : X → ℝ, Continuous p ∧
      (∀ x, f x ^ n ≤ p x) ∧ (∀ x, p x ≤ ((n : ℝ) + 1) ^ m * f x ^ n)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with neg|na
    · exact Eventually.of_forall fun y => neg.trans_le (nn y)
    obtain ⟨n, pos, gap⟩ := separate m na ha
    obtain ⟨p, c, l, r⟩ := h n pos
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds (gap.trans_le (l x)))] with y hy
    exact lt_of_pow_lt_pow_left₀ n (nn y)
      ((mul_lt_mul_iff_of_pos_left (by positivity)).mp ((Set.mem_Ioi.mp hy).trans_le (r y)))
  · intro b hb
    obtain ⟨n, pos, gap⟩ := separate m (nn x) hb
    obtain ⟨p, c, l, r⟩ := h n pos
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds ((r x).trans_lt gap))] with y hy
    exact lt_of_pow_lt_pow_left₀ n ((nn x).trans hb.le) ((l y).trans_lt hy)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
