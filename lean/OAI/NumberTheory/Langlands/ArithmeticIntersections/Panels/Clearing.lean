module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.Terminal

/-!
### Converting diptych receipts to pulse costs

Part of a shortcut proof target for Paper 3 classical RH via Paper 1 KRIN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

open Real Set MeasureTheory Filter Topology
set_option autoImplicit false

def low (A : ℝ) := A / exp u
def r (j : Nat.Primes → ℕ) (p : Nat.Primes) := (p.val : ℝ)^j p
def span (A X r : ℝ) :=
  max 0 (1 / max (low (A / exp X)) (low A / r) - 1 / min (A / exp X) (A / r))

/-- Height budget for one good band, with surcharge for below-maximal entropy. -/
def Fit (C T m A W h e : ℝ) : Prop :=
  0 ≤ W - m*u - e ∧
    A*h - m*(exp u-1)*W + m*T*(W - m*u - e) ≤ C*m^2

lemma low_pos {A : ℝ} (hA : 0 < A) : 0 < low A := by
  unfold low; positivity
lemma low_lt {A : ℝ} (hA : 0 < A) : low A < A :=
  div_lt_self hA (one_lt_exp_iff.mpr u_pos)
lemma low_double {A : ℝ} (hA : 0 < A) : A ≤ 2 * low A := by
  rw [low, ← mul_div_assoc, le_div_iff₀ (exp_pos _), mul_comm 2]
  have h := exp_strictMono (show u < log 2 by linarith [u_short, u_pos])
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at h
  exact mul_le_mul_of_nonneg_left h.le hA.le
lemma low_log {A : ℝ} (hA : 0 < A) : log (A / low A) = u := by
  simp [low, hA.ne']

private lemma overlap_le {A : ℝ} (hA : 0 < A) (X Y : ℝ) :
    overlap (X - Y) ≤ A / exp Y * span A X (exp Y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  rw [overlap, mul_sub]
  apply sub_le_sub
  · rcases max_choice (low (A / exp X)) (low A / exp Y) with h|h <;> rw [h]
    · refine (exp_le_exp.mpr (min_le_right ..)).trans_eq ?_
      rw [exp_add, exp_sub, low]; field_simp
    · refine (exp_le_exp.mpr (min_le_left ..)).trans_eq ?_
      rw [low]; field_simp
  · rcases min_choice (A / exp X) (A / exp Y) with h|h <;> rw [h]
    · refine le_of_eq_of_le ?_ (exp_le_exp.mpr (le_max_right ..))
      rw [exp_sub]; field_simp
    · refine le_of_eq_of_le ?_ (exp_le_exp.mpr (le_max_left ..))
      rw [exp_zero]; field_simp

def μ (m n A X : ℝ) :=
  m * log (A / low A) + n * log ((A/exp X) / low (A/exp X))
def ν (m n A X : ℝ) :=
  m * (1 / low A - 1 / A) + n * (1 / low (A/exp X) - 1 / (A/exp X))
def δ (m n : ℝ) (j : Nat.Primes → ℕ) (p : Nat.Primes) :=
  (m - n) * logPrime p / r j p

/-- Lyre inequality at our two bands. -/
def Bill (X : ℝ) (S : Finset Nat.Primes) (j : Nat.Primes → ℕ)
    (m n A W h₁ e₁ h₂ e₂ : ℝ) : Prop :=
  (∑ p ∈ S, n * δ m n j p * span A X (r j p)) ≤
    h₁ + h₂ - ν m n A X * W + ν m n A X * μ m n A X +
    (ν m n A X + ∑ p ∈ S, δ m n j p / low (A/exp X)) *
      (log 2 + 2*W - μ m n A X - e₁ - e₂)

private lemma fee_le {A m n X : ℝ} (S : Finset Nat.Primes) (j : Nat.Primes → ℕ)
    (hA : 0 < A) (hm : n ≤ m) (hn : 0 ≤ n) :
    n * (m-n) * fees X S j ≤ A * ∑ p ∈ S, n * δ m n j p * span A X (r j p) := by
  rw [fees, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (overlap_le hA X (j p * logPrime p)) (logPrime_pos p).le)
    (mul_nonneg hn (sub_nonneg.mpr hm))).trans_eq ?_
  have er : exp (j p * logPrime p) = r j p := by
    rw [exp_nat_mul, logPrime, exp_log (by exact_mod_cast p.2.pos), r]
  rw [er, δ]; ring

def penalty (X : ℝ) (S : Finset Nat.Primes) (j : Nat.Primes → ℕ) :=
  (exp u-1)*(1+exp X) + ∑ p ∈ S, (logPrime p / r j p) * (exp X * exp u)

lemma r_pos (j : Nat.Primes → ℕ) (p) : 0 < r j p :=
  pow_pos (by exact_mod_cast p.2.pos) _

lemma penalty_pos (X : ℝ) (S : Finset Nat.Primes) (j : Nat.Primes → ℕ) :
    0 < penalty X S j :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr u_pos)) (by positivity))
    (Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (logPrime_pos p).le (r_pos j p).le) (by positivity))

private lemma ν_eq {A : ℝ} (hA : 0 < A) (m n X : ℝ) :
    A * ν m n A X = (exp u - 1) * (m + n * exp X) := by
  unfold ν low; field_simp

private lemma penalty_le {A m n X : ℝ} (S : Finset Nat.Primes) (j : Nat.Primes → ℕ)
    (hA : 0 < A) (hm : n ≤ m) (hn : 0 ≤ n) :
    A * (ν m n A X + ∑ p ∈ S, δ m n j p / low (A/exp X)) ≤ m * penalty X S j := by
  rw [penalty, mul_add, ν_eq hA, mul_add m (_*_) (∑ _ ∈ _, _)]
  apply add_le_add
  · rw [mul_left_comm m, mul_add m, mul_one]
    have hu : 0 < exp u - 1 := sub_pos.mpr (one_lt_exp_iff.mpr u_pos)
    exact mul_le_mul_of_nonneg_left
      (by gcongr) hu.le
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    calc
      _ = (m-n) * ((logPrime p / r j p)*(exp X*exp u)) := by
        unfold δ low; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ hn) (mul_nonneg
        (div_nonneg (logPrime_pos p).le (r_pos j p).le) (by positivity))

private lemma comparable {m n X : ℝ} (hX : 2 ≤ X) (hn : 0 ≤ n) (h : b X*m ≤ 2*n) :
    m ≤ exp X * n := by
  have hh : 2 ≤ b X * exp X := by
    rw [b, ← exp_add]
    linarith [add_one_le_exp (-X/2+X)]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hh hn]) (b_pos X)

private lemma penalties {A m n X W e₁ e₂ T v : ℝ} (hX : 2 ≤ X) (hT : 0 ≤ T)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (h : b X*m ≤ 2*n) (hex : T * log 2 ≤ m)
    (he₁ : 0 ≤ W-m*u-e₁) (he₂ : 0 ≤ W-n*u-e₂)
    (hv : A * v ≤ m*T) :
    A * v * (log 2 + 2*W - (m+n)*u - e₁ - e₂) ≤
      m^2 + m*T*(W-m*u-e₁) + exp X*(n*T*(W-n*u-e₂)) := by
  rw [show log 2 + 2*W - (m+n)*u - e₁ - e₂ = log 2 + (W-m*u-e₁) + (W-n*u-e₂) by ring,
    mul_add, mul_add _ (log 2)]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right hv he₁)) ?_
  · refine (mul_le_mul_of_nonneg_right hv (log_pos (by norm_num)).le).trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left hex hm
  · rw [← mul_assoc (exp X), ← mul_assoc (exp X)]
    exact mul_le_mul_of_nonneg_right
      (hv.trans (mul_le_mul_of_nonneg_right (comparable hX hn h) hT)) he₂

/-- Given two good band packets with the diptych inequality, pay all the fees. -/
lemma clears {A m n X W C h₁ h₂ e₁ e₂ : ℝ} {S : Finset Nat.Primes} {j : Nat.Primes → ℕ}
    (hA : 0 < A) (hX : 2 ≤ X) (hm : n ≤ m) (hn : 0 ≤ n) (h : b X*m ≤ 2*n)
    (hex : penalty X S j * log 2 ≤ m)
    (hfit : Fit C (penalty X S j) m A W h₁ e₁)
    (hfit' : Fit C (penalty X S j) n (A / exp X) W h₂ e₂)
    (bill : Bill X S j m n A W h₁ e₁ h₂ e₂) :
    n * (m-n) * fees X S j ≤ due X (C+1) m n := by
  have hp := penalties hX (penalty_pos X S j).le (hn.trans hm) hn h hex hfit.1 hfit'.1
    (penalty_le S j hA hm hn)
  unfold Bill at bill
  rw [μ, low_log hA, low_log (by positivity), ← add_mul m n u] at bill
  refine (fee_le S j hA hm hn).trans ((mul_le_mul_of_nonneg_left bill hA.le).trans ?_)
  have hs : exp X * (A / exp X) = A := by field_simp
  have hn2 : 0 ≤ exp X * n^2 := by positivity
  rw [due]
  linear_combination hp + hfit.2 + exp X * hfit'.2 - h₂ * hs +
    ((m+n)*u - W) * (ν_eq hA m n X) + hn2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels
