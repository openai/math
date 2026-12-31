module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Digits of an integer

Part of TP AV. We encode an integer `⌊F*y+o⌋`
at fine resolution as a sum of geometrically-weighted bits.
The source of robustness is a *different jitter at each scale*.
At scale `q`, the contribution is the correction from one
rounding to the next.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook

open Finset Filter Real

def factor (n : ℕ) : ℝ := 2 ^ (20*n)
lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

/-- Levels `q = 0,...,Q` from coarse to fine. Coarsest scale
chosen for inputs of size `factor n / (16σ)`. -/
structure Grid (n : ℕ) (σ : ℝ) where
  Q : ℕ
  many : n ≤ Q
  fits : Q ≤ 20*n
  ge : 4 ≤ Q
  pos : 0 < σ
  low : 2^Q * σ ≤ factor n
  high : factor n ≤ 2^(Q+1) * σ

namespace Grid

variable {n : ℕ} {σ : ℝ} (g : Grid n σ) {p q : ℕ}

theorem available (hσ : 1 ≤ σ) : ∀ᶠ n in atTop, Nonempty (Grid n σ) := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have hσ' : 0 < σ := by linarith
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_pow_atTop_atTop_of_one_lt h2).eventually (eventually_ge_atTop σ)] with n hn h
  have lo : 2^n ≤ factor n / σ := by
    rw [le_div_iff₀ hσ']
    calc
      2^n * σ ≤ 2^n * 2^n := by gcongr
      _ ≤ factor n := by unfold factor; rw [← pow_add, pow_le_pow_iff_right₀ h2]; omega
  have hi : factor n / σ ≤ factor n := div_le_self (factor_pos _).le hσ
  obtain ⟨Q, l, r⟩ := exists_nat_pow_near ((one_le_pow₀ h2.le).trans lo) h2
  have many : n ≤ Q := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h2).mp (lo.trans_lt r))
  exact ⟨⟨Q, many, (pow_le_pow_iff_right₀ h2).mp (l.trans hi), hn.trans many,
    hσ', (le_div_iff₀ hσ').mp l, (div_le_iff₀ hσ').mp r.le⟩⟩

def S (q : ℕ) : ℤ := 2^(g.Q-q)

lemma S_pos (q : ℕ) : 0 < (g.S q : ℝ) := by unfold S; positivity

lemma S_mul (hq : q ≤ g.Q) : (g.S q : ℝ) * 2^q = 2^g.Q := by
  unfold S
  push_cast
  rw [← pow_add, Nat.sub_add_cancel hq]

lemma S_next (hq : q < g.Q) : g.S q = 2 * g.S (q+1) := by
  unfold S
  rw [← pow_succ']
  congr 1
  omega

lemma S_last : g.S g.Q = 1 := by simp [S]

/-- At `q < Q`, index `p=2q` has positive weight, `p=2q+1` negative. -/
def weight (p : ℕ) : ℤ :=
  if p/2 < g.Q then if p%2 = 0 then g.S (p/2+1) else -g.S (p/2+1)
  else 0

lemma decay (p : ℕ) :
    |(g.weight p : ℝ)| ≤ factor n * exp (- (p : ℝ) / 100) / σ := by
  have F := factor_pos n
  have P := g.pos
  by_cases hp : p/2 < g.Q
  swap
  · rw [weight, ite_eq_right hp, Int.cast_zero, abs_zero]; positivity
  let r := p/2+1
  have sign : |(g.weight p : ℝ)| = (g.S r : ℝ) := by
    rw [weight, ite_eq_left hp]
    change |((if p%2 = 0 then g.S r else -g.S r : ℤ) : ℝ)| = _
    split <;> simp [abs_of_pos (g.S_pos r)]
  have pr : (p : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast show p ≤ 2*r by unfold r; omega
  have e : exp ((p:ℝ)/100) ≤ 2^r := by
    calc
      exp ((p:ℝ)/100) ≤ exp (r * (1/2)) := by gcongr; linarith
      _ ≤ 2^r := by
        rw [exp_nat_mul]
        gcongr
        exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
          (by norm_num)
  rw [sign, le_div_iff₀ P, neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
    mul_right_comm]
  apply le_trans _ g.low
  rw [← g.S_mul (show r ≤ g.Q from hp)]
  have s := g.S_pos r
  gcongr

/-- Offset sequence. Its final (finest-scale) offset is zero,
since connection there must be exact with prescribed rounding. -/
structure Shift where
  t : ℕ → ℝ
  coarse : ∀ q < g.Q, t q ∈ Set.Icc (1/4) (1/2)
  fine : t g.Q = 0

variable {g} {A y o : ℝ}

/-- Rounded coefficients at each level. -/
def rounded (u : Shift g) (A : ℝ) (q : ℕ) : ℤ := ⌊A / g.S q + u.t q⌋

lemma exact_last (u : Shift g) (A : ℝ) : rounded u A g.Q = ⌊A⌋ := by
  simp [rounded, g.S_last, u.fine]

lemma quiet_first (u : Shift g) (hy : σ * |y| ≤ 1/16) (ho : o ∈ Set.Ico 0 1) :
    rounded u (factor n * y + o) 0 = 0 := by
  have s : (g.S 0 : ℝ) = 2^g.Q := by simpa using g.S_mul (Nat.zero_le _)
  have big : (16 : ℝ) ≤ 2^g.Q := by
    rw [show (16 : ℝ) = 2^4 by norm_num, pow_le_pow_iff_right₀ (by norm_num)]
    exact g.ge
  have small : |factor n * y| ≤ 2^g.Q / 8 := by
    rw [abs_mul, abs_of_pos (factor_pos n)]
    apply (mul_le_mul_of_nonneg_right g.high (abs_nonneg y)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hy (by positivity)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have sm : |(factor n * y + o) / (g.S 0 : ℝ)| ≤ 1/4 := by
    rw [s, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^g.Q), div_le_iff₀ (by positivity)]
    linarith [abs_add_le (factor n * y) o, abs_of_nonneg ho.1, ho.2]
  obtain ⟨l, r⟩ := abs_le.mp sm
  obtain ⟨l', r'⟩ := u.coarse 0 (lt_of_lt_of_le (by decide) g.ge)
  rw [rounded, Int.floor_eq_iff, Int.cast_zero]
  constructor <;> linarith

/-- The correction paid for refining from `q` to `q+1`. -/
def digit (u : Shift g) (A : ℝ) (q : ℕ) : ℤ :=
  rounded u A (q+1) - 2 * rounded u A q

private lemma diff_round (x t t' : ℝ) (h : t' - 2*t ∈ Set.Icc (-1) 0) :
    -2 < ⌊2*x+t'⌋ - 2*⌊x+t⌋ ∧ ⌊2*x+t'⌋ - 2*⌊x+t⌋ < 2 := by
  constructor
  · exact_mod_cast show (-2:ℝ) < (⌊2*x+t'⌋:ℝ) - 2*(⌊x+t⌋:ℝ) from by
      linarith [h.1, Int.lt_floor_add_one (2*x+t'), Int.floor_le (x+t)]
  · exact_mod_cast show (⌊2*x+t'⌋:ℝ) - 2*(⌊x+t⌋:ℝ) < 2 from by
      linarith [h.2, Int.floor_le (2*x+t'), Int.lt_floor_add_one (x+t)]

lemma digits (u : Shift g) (A : ℝ) (hq : q < g.Q) :
    -2 < digit u A q ∧ digit u A q < 2 := by
  obtain ⟨l, r⟩ := u.coarse q hq
  have step : A / (g.S (q+1) : ℝ) = 2 * (A / (g.S q : ℝ)) := by
    rw [g.S_next hq]
    push_cast
    ring
  rw [digit, rounded, rounded, step]
  apply diff_round
  rcases lt_or_eq_of_le (show q+1 ≤ g.Q from hq) with h|h
  · obtain ⟨l', r'⟩ := u.coarse (q+1) h
    constructor <;> linarith
  · rw [h, u.fine]
    constructor <;> linarith

/-- Two bits per correction. Mutually exclusive. -/
def bit (u : Shift g) (A : ℝ) (p : ℕ) : Bool :=
  decide (p/2 < g.Q ∧ digit u A (p/2) = if p%2 = 0 then 1 else -1)

private lemma step (u : Shift g) (A : ℝ) (hq : q < g.Q) :
    (if bit u A (2*q) then g.weight (2*q) else 0) +
      (if bit u A (2*q+1) then g.weight (2*q+1) else 0) =
      digit u A q * g.S (q+1) := by
  simp only [bit, weight, show 2*q/2 = q by omega, show (2*q+1)/2 = q by omega,
    show 2*q%2 = 0 by omega, show (2*q+1)%2 = 1 by omega]
  have d := digits u A hq
  have : digit u A q = -1 ∨ digit u A q = 0 ∨ digit u A q = 1 := by omega
  rcases this with h|h|h <;> simp [hq, h]

lemma partial_sum (u : Shift g) (base : rounded u A 0 = 0) (hq : q ≤ g.Q) :
    ∑ p ∈ range (2*q), (if bit u A p then g.weight p else 0) =
      rounded u A q * g.S q := by
  induction q with
  | zero => simp [base]
  | succ q ih =>
    rw [show 2*(q+1) = 2*q+1+1 by omega, sum_range_succ, sum_range_succ, ih (by omega),
      add_assoc, step u A hq, digit, g.S_next hq]
    ring

theorem reconstruct (u : Shift g) (hy : σ * |y| ≤ 1/16) (ho : o ∈ Set.Ico 0 1) :
    ⌊factor n * y + o⌋ =
      ∑ p ∈ range (40*n), (if bit u (factor n * y + o) p then g.weight p else 0) := by
  have h := partial_sum u (quiet_first u hy ho) (le_refl g.Q)
  rw [exact_last, g.S_last, mul_one] at h
  rw [← h]
  refine sum_subset (range_mono (by have := g.fits; omega)) ?_
  intro p _ hp
  rw [mem_range] at hp
  simp [weight, show ¬ p/2 < g.Q by omega]

lemma find_round (u : Shift g) {A A' : ℝ} (h : bit u A p ≠ bit u A' p) :
    ∃ q ≤ g.Q, q ≤ p+1 ∧ rounded u A q ≠ rounded u A' q := by
  by_contra! bad
  apply h
  by_cases hp : p/2 < g.Q
  · rw [bit, bit]
    simp [digit, hp, bad _ hp.le (by omega), bad (p/2+1) hp (by omega)]
  · simp [bit, hp]

private lemma gap_floor {x y a : ℝ} (h : ⌊x⌋ ≠ ⌊y⌋) (gap : ∀ m : ℤ, a ≤ |x - m|) :
    a ≤ |x - y| := by
  rcases lt_or_gt_of_ne h with q|q
  · refine (gap ⌊y⌋).trans ?_
    have z : x < (⌊y⌋ : ℝ) := Int.floor_lt.mp q
    rw [abs_of_neg (sub_neg.mpr z)]
    linarith [Int.floor_le y, neg_le_abs (x-y)]
  · refine (gap ⌊x⌋).trans ?_
    have z : y < (⌊x⌋ : ℝ) := Int.floor_lt.mp q
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [le_abs_self (x-y)]

/-- A pointwise condition for robust bit splits. `D` governs
the allowed exceptional mass fraction. -/
def Robust (u : Shift g) (D : ℕ) (A : ℝ) : Prop :=
  ∀ q ≤ g.Q, ∀ m : ℤ, 1 / (16 * 2^(D+q)) ≤ |A / g.S q + u.t q - m|

private lemma charge_rate (D : ℕ) (h : q ≤ p+1) :
    64 * 2^(D+q) * 2^q ≤ exp ((D+8:ℝ)*(p+1:ℝ)) := by
  have h' : D+q+q+6 ≤ (D+8)*(p+1) := by nlinarith
  calc
    _ = (2 : ℝ)^(D+q+q+6) := by ring
    _ ≤ exp 1 ^ (D+q+q+6) := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one]
      gcongr
      exact_mod_cast h'

/-- Opposite bits force separation on normalized inputs.
Uniform in `σ` and final resolution `n`. -/
theorem gap (u : Shift g) {D : ℕ} {y' : ℝ}
    (hy : Robust u D (factor n * y + o))
    (h : bit u (factor n * y + o) p ≠ bit u (factor n * y' + o) p) :
    2 ≤ exp ((D+8:ℝ)*(p+1:ℝ)) * σ * |y-y'| := by
  obtain ⟨q, hq, hp, ne⟩ := find_round u h
  have lo := gap_floor ne (hy q hq)
  have s := g.S_pos q
  have P := g.pos
  have rate : factor n / g.S q ≤ 2 * 2^q * σ := by
    rw [div_le_iff₀ s]
    apply g.high.trans
    rw [pow_succ, ← g.S_mul hq]
    exact le_of_eq (by ring)
  rw [add_sub_add_right_eq_sub, ← sub_div, add_sub_add_right_eq_sub, ← mul_sub,
    mul_div_right_comm, abs_mul, abs_of_pos (div_pos (factor_pos n) s)] at lo
  calc
    (2:ℝ) ≤ (factor n / g.S q * |y-y'|) * (16 * 2^(D+q)) * 2 := by
      nth_rw 1 [← one_mul (2:ℝ)]
      gcongr
      exact (div_le_iff₀ (by positivity)).mp lo
    _ ≤ (2 * 2^q * σ * |y-y'|) * (16 * 2^(D+q)) * 2 := by gcongr
    _ = 64 * 2^(D+q) * 2^q * σ * |y-y'| := by ring
    _ ≤ _ := by gcongr; exact charge_rate D hp

end Grid

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook
