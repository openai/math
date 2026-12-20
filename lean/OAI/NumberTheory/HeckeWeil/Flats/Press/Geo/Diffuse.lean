module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Probe

/-!
# Smooth forecasts to coordinate refresh subpack sizes

Use pressure (relative total-load forecast) to subdivide each pack
into subpacks, so non-singleton subpacks have bounded forecast.
Smoothing ensures comparable sizes at neighbors. Still a good bound
on the number of subpacks over live bases.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

def g (D : Type) [Fintype D] : ℝ := Fintype.card (Role D)
lemma g1 (D : Type) [Fintype D] : 1 ≤ g D := by unfold g; exact_mod_cast Fintype.card_pos
lemma g0 (D : Type) [Fintype D] : 0 < g D := zero_lt_one.trans_le (g1 D)

/-- Diffuse with half damping, finite range. -/
def diffuse : {n : ℕ} → View k D n → ℝ
  | 0, w => min (2 ^ k) (forecast w none)
  | _ + 1, w => min (2 ^ k) (forecast w none) + (∑ r, diffuse (child w r)) / (2 * g D)

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

def seed b := min (2 ^ k) (rel f b none)

/-- Smoothed pressure at depth `n`. -/
def P (n : ℕ) b := diffuse (win f n b)

lemma P_zero b : P f 0 b = seed f b := by rw [P, diffuse, forecast_win]; rfl

lemma P_succ n b :
    P f (n + 1) b = seed f b + (∑ r, P f n (nb f b r)) / (2 * g D) := by
  rw [P, diffuse, forecast_win]
  simp_rw [child_win]
  rfl

omit [AddCommGroup Y] in
lemma seed0 b : 0 ≤ seed f b := le_min (by positivity) (rel0 ..)

lemma P0 n b : 0 ≤ P f n b := by
  induction n generalizing b with
  | zero => rw [P_zero]; exact seed0 ..
  | succ n ih =>
    rw [P_succ]
    exact add_nonneg (seed0 ..) (div_nonneg (sum_nonneg fun _ _ => ih _)
      (by have := g0 D; positivity))

lemma seed_le n b : seed f b ≤ P f n b := by
  cases n with
  | zero => rw [P_zero]
  | succ n =>
    rw [P_succ]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun r _ => P0 f n (nb f b r))
      (by have := g0 D; positivity))

lemma damp (x : Role D → ℝ) (L : ℝ) (h : ∀ r, x r ≤ L) :
    (∑ r, x r) / (2 * g D) ≤ L / 2 := by
  rw [div_le_iff₀ (by have := g0 D; positivity)]
  refine (sum_le_sum (fun r _ => h r)).trans ?_
  rw [sum_const, card_univ, g, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The last term decays geometrically. -/
lemma tail n b : P f (n + 1) b - P f n b ≤ (2 : ℝ) ^ k / 2 ^ (n + 1) := by
  induction n generalizing b with
  | zero =>
    rw [P_succ, P_zero, add_sub_cancel_left, pow_one]
    refine damp _ _ fun r => ?_
    rw [P_zero]; exact min_le_left ..
  | succ n ih =>
    rw [P_succ, P_succ f n b, add_sub_add_left_eq_sub, ← sub_div, ← sum_sub_distrib,
      pow_succ, ← div_div (2 ^ k : ℝ)]
    apply damp; intro r; exact ih _

/-- At depth `k` a neighbor's pressure influences ours up to constant loss. -/
lemma nearby b r : P f k (nb f b r) ≤ 2 * g D * (P f k b + 1) := by
  have h := tail f k b
  rw [pow_succ, ← div_div, div_self (by positivity)] at h
  rw [← div_le_iff₀' (by have := g0 D; positivity)]
  calc
    _ ≤ (∑ s, P f k (nb f b s)) / (2 * g D) := by
      have := g0 D
      gcongr
      exact single_le_sum (fun s _ => P0 f k (nb f b s)) (mem_univ r)
    _ ≤ _ := by linarith [P_succ f k b, seed0 f b]

include good in
/-- L¹ cost: only factor 2. -/
lemma total_P n : ∑ b, P f n b ≤ 2 * ((active f).card : ℝ) := by
  have base := (sum_le_sum (fun b _ => min_le_right (2 ^ k) (rel f b none))).trans (sum_rel f)
  induction n with
  | zero =>
    simp_rw [P_zero]
    exact base.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  | succ n ih =>
    simp_rw [P_succ]
    rw [sum_add_distrib, ← sum_div, sum_comm (γ := B) (α := Role D)]
    conv_rhs => rw [two_mul]
    refine add_le_add base ?_
    refine (damp _ _ (fun r => (nb_sum f good r (P f n)).trans_le ih)).trans ?_
    exact le_of_eq (by ring)

/-- Largest packet exponent with acceptable pressure, or zero. -/
def cut (k : ℕ) (x : ℝ) : ℕ := Nat.findGreatest (fun t => 2 ^ t * x ≤ 2 ^ k) k

lemma cut_le (k : ℕ) x : cut k x ≤ k := Nat.findGreatest_le _

lemma cut_low {k : ℕ} {x} (h : cut k x ≠ 0) : 2 ^ (cut k x) * x ≤ 2 ^ k :=
  Nat.findGreatest_of_ne_zero (P := fun t => 2 ^ t * x ≤ 2 ^ k) (n := k) rfl h

lemma cut_high {k : ℕ} {x} (h : cut k x ≠ k) : 2 ^ k ≤ 2 ^ (cut k x) * 2 * x := by
  rw [← pow_succ]
  by_contra! hl
  have : cut k x + 1 ≤ cut k x :=
    Nat.le_findGreatest ((cut_le ..).lt_of_ne h) hl.le
  omega

def spanWin (w : View k D k) := cut k (diffuse w)

/-- Subpack size exponent. -/
def span b := cut k (P f k b)

lemma span_le b : span f b ≤ k := cut_le ..

lemma span_low {b} (h : span f b ≠ 0) :
    2 ^ span f b * rel f b none ≤ 2 ^ k := by
  have em : 2 ^ span f b * seed f b ≤ 2 ^ k :=
    (mul_le_mul_of_nonneg_left (seed_le f k b) (by positivity)).trans (cut_low h)
  unfold seed at em
  rcases min_choice (2 ^ k) (rel f b none) with l | l
  · rw [l] at em
    exact (not_lt.mpr em (lt_mul_of_one_lt_left (by positivity)
      (one_lt_pow₀ (by norm_num) h))).elim
  · rwa [l] at em

lemma span_ratio b r :
    (2 : ℝ) ^ span f b ≤ 2 ^ span f (nb f b r) * (8 * g D) := by
  have := g0 D
  have sk : (2 : ℝ) ^ span f b ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (span_le ..)
  by_cases easy : span f b ≤ span f (nb f b r)
  · exact (pow_le_pow_right₀ (by norm_num) easy).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [g1 D]))
  have src : span f b ≠ 0 := by omega
  have tgt : span f (nb f b r) ≠ k := by have := span_le f b; omega
  have sp : 2 ^ span f b * (P f k b + 1) ≤ 2 * 2 ^ k := by
    rw [mul_add, mul_one, two_mul]
    exact add_le_add (cut_low src) sk
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ k by positivity)
  calc
    _ ≤ 2 ^ span f b * (2 ^ span f (nb f b r) * 2 * (2 * g D * (P f k b + 1))) := by
      gcongr 1
      exact (cut_high tgt).trans (mul_le_mul_of_nonneg_left (nearby f b r) (by positivity))
    _ = (2 ^ span f (nb f b r) * 4 * g D) * (2 ^ span f b * (P f k b + 1)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left sp (by positivity)).trans ?_
      exact le_of_eq (by ring)

include good in
lemma span_count :
    (∑ b ∈ active f, ((heads k (span f b)).card : ℝ)) ≤ 8 * (active f).card := by
  have each b : ((heads k (span f b)).card : ℝ) ≤ 1 + 2 * P f k b := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ span f b by positivity)
    have eq := congrArg (Nat.cast (R := ℝ)) (card_heads (span_le f b))
    push_cast at eq
    rw [eq]
    by_cases h : span f b = k
    · rw [h]
      exact le_mul_of_one_le_left (by positivity) (by linarith [P0 f k b])
    · have : 2 ^ k ≤ 2 ^ span f b * 2 * P f k b := cut_high h
      linarith [show (0 : ℝ) ≤ 2 ^ span f b by positivity]
  refine (sum_le_sum (fun b _ => each b)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have t := (sum_le_sum_of_subset_of_nonneg (subset_univ (active f))
    (fun b _ _ => P0 f k b)).trans (total_P f good k)
  linarith

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
