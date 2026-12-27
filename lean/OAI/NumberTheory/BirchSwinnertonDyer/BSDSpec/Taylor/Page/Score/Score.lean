module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Gamma
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three moments: scores and the archimedean end
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score

open Real
namespace Logs

variable {R : Type} [Field R]

def w (p : R) (k : ℕ) := (p-2^k)/(p+2^k)

def core (x : R) := x + x^3/3 + x^5/5 + x^7/7

def lo (p : R) (k : ℕ) :=
  (k:R)*(693147/1000000) + 2*core (w p k)

def hi (p : R) (k : ℕ) :=
  let x := w p k
  (k:R)*(693148/1000000) + 2*(core x + x^9/(1-x^2))

lemma sandwich (p : ℝ) (k : ℕ) (hp : 2^k ≤ p) :
    lo p k ≤ log p ∧ log p ≤ hi p k := by
  have ht : 0 < (2:ℝ)^k := by positivity
  have hp0 : 0 < p := ht.trans_le hp
  let x := w p k
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hp) (by positivity)
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : log ((1+x)/(1-x)) = log p - k*log 2 := by
    have he' : (1+x)/(1-x) = p/(2^k) := by
      rw [div_eq_div_iff (sub_pos.mpr hx').ne' ht.ne']
      unfold x w
      field_simp
      ring
    rw [he', log_div hp0.ne' ht.ne', log_pow]
  have hl := sum_range_le_log_div hx hx' 4
  have hh := log_div_le_sum_range_add hx hx' 4
  rw [he] at hl hh
  norm_num [Finset.sum_range_succ] at hl hh
  have kl := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k)
  have kh := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k)
  unfold x at hl hh
  simp only [lo,hi,core]
  constructor
  · linarith only [hl,kl,Nat.cast_nonneg (α := ℝ) k]
  · linarith only [hh,kh,Nat.cast_nonneg (α := ℝ) k]

end Logs

/-- A score (linear functional on Taylor coefficients 0 through 3). -/
structure S where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def dot (s : S) (f : ℕ → ℝ) := s.a * f 0 + s.b * f 1 + s.c * f 2 + s.d * f 3

def rank : S := ⟨0,-0.375,-0.75,-0.75⟩
def lower : S := ⟨-1,-0.6875,-0.375,-0.125⟩
def upper : S := ⟨1,0.36875,-0.225,-0.775⟩

/-- Additive constants for upper (+mid-cost) and lower (−mid). -/
def mid := 11/6 - 2 * log 3
def cost : ℝ := 2.4 * (7/8)^2

def budget (s : S) : ℝ :=
  dot ⟨|s.a|,|s.b|,|s.c|,|s.d|⟩ (fun j => error 3 j 81)

/-! ### Log bounds -/

private theorem logs2 : 0.69314 ≤ log 2 ∧ log 2 ≤ 0.69315 := by
  constructor
  · linarith [log_two_gt_d9]
  · linarith [log_two_lt_d9]

private theorem logs3 : 1.09860 ≤ log 3 ∧ log 3 ≤ 1.09863 := by
  obtain ⟨l,h⟩ := Logs.sandwich 3 1 (by norm_num)
  exact ⟨le_trans (by norm_num [Logs.lo,Logs.core,Logs.w]) l,
    le_trans h (by norm_num [Logs.hi,Logs.core,Logs.w])⟩

private theorem logs6 : log 6 = log 2 + log 3 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem logs81 : 4 ≤ log 81 ∧ log 81 ≤ 4.395 := by
  rw [show (81:ℝ) = 3^4 by norm_num, log_pow]
  push_cast
  constructor <;> linarith [logs3.1, logs3.2]

variable {P : Page}

private theorem log_A (hn : 0 < P.N) (hb : P.N ≤ 389) : log P.A ≤ 1.144 := by
  suffices P.A ≤ 3.1391 by
    refine le_trans (log_le_log (by unfold A; positivity) this) ?_
    exact le_trans (Logs.sandwich 3.1391 1 (by norm_num)).2
      (by norm_num [Logs.hi,Logs.core,Logs.w])
  rw [A, div_le_iff₀ (by positivity), sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (389:ℝ) := by exact_mod_cast hb
    _ ≤ (3.1391 * (2 * 3.141592))^2 := by norm_num
    _ ≤ _ := by gcongr; exact pi_gt_d6.le

private theorem log_A' (hn : P.N = 389) : 1.1435 ≤ log P.A := by
  suffices 3.1388 ≤ P.A by
    refine le_trans ?_ (log_le_log (by norm_num) this)
    exact le_trans (by norm_num [Logs.lo,Logs.core,Logs.w])
      (Logs.sandwich 3.1388 1 (by norm_num)).1
  rw [A, hn, le_div_iff₀ (by positivity), le_sqrt (by positivity) (by positivity)]
  calc
    _ ≤ (3.1388 * (2 * (3.1416:ℝ)))^2 := by gcongr; exact pi_lt_d4.le
    _ ≤ ↑(389:ℕ) := by norm_num

theorem log_targets : log 0.537 < -0.535 ∧ 0.215 < log 1.240 := by
  constructor
  · suffices 0.535 < log (0.537⁻¹) by rw [log_inv] at this; linarith
    exact lt_of_lt_of_le (by norm_num [Logs.lo,Logs.core,Logs.w])
      (Logs.sandwich (0.537⁻¹) 0 (by norm_num)).1
  · exact lt_of_lt_of_le (by norm_num [Logs.lo,Logs.core,Logs.w])
      (Logs.sandwich 1.240 0 (by norm_num)).1

/-! ### Gamma expansion constants -/

private theorem harmonic256 :
    6.12434 ≤ harmonic 256 ∧ harmonic 256 ≤ 6.12435 := by decide +kernel

private theorem gamma :
    0.572 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.5793 := by
  have hlog : log 256 = 8*log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num, log_pow]
    norm_num
  constructor
  · refine le_trans ?_ (eulerMascheroniSeq_lt_eulerMascheroniConstant 255).le
    rw [eulerMascheroniSeq, show (↑(255:ℕ)+1:ℝ) = 256 by norm_num, hlog]
    have hh := harmonic256.1
    rw [harmonic_succ 255, ← Rat.cast_le (K := ℝ)] at hh
    push_cast at hh
    linarith [logs2.2]
  · refine le_trans (eulerMascheroniConstant_lt_eulerMascheroniSeq' 256).le ?_
    rw [eulerMascheroniSeq', _root_.ite_eq_right (by decide), Nat.cast_ofNat, hlog]
    have hh := harmonic256.2
    rw [← Rat.cast_le (K := ℝ)] at hh
    push_cast at hh
    linarith [logs2.1]

open Finset Filter Topology

private theorem tail3 : 0.0399 ≤ tail 3 3 := by
  refine le_trans ?_ ((tail_sum 3 3 (by decide)).summable.sum_le_tsum (range 64)
    (fun _ _ => by positivity))
  have h : (0.0399 : ℚ) ≤ ∑ k ∈ range 64, 1 / ((3:ℚ)+k+1)^3 := by decide +kernel
  rw [← Rat.cast_le (K := ℝ)] at h
  push_cast at h ⊢
  exact h

private theorem tail2 : 0.28369 ≤ tail 3 2 := by
  have ha (n : ℕ) (hn : 64 ≤ n) :
      0.28369 ≤ (∑ k ∈ range n, 1 / ((3:ℝ)+k+1)^2) + 1/((3:ℝ)+n+1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h : (0.28369 : ℚ) ≤ (∑ k ∈ range 64, 1 / ((3:ℚ)+k+1)^2) +
          1/((3:ℚ)+↑(64:ℕ)+1) := by decide +kernel
      rw [← Rat.cast_le (K := ℝ)] at h
      push_cast at h ⊢
      exact h
    | succ n _ ih =>
      rw [sum_range_succ, add_assoc]
      refine ih.trans (add_le_add le_rfl ?_)
      push_cast
      field_simp
      nlinarith
  have h : Tendsto (fun n : ℕ => 1/((3:ℝ)+n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  have hh := (tail_sum 3 2 (by decide)).tendsto_sum_nat.add h
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [eventually_ge_atTop 64] with n hn
  push_cast
  exact ha n hn

/-! ### Archimedean scores -/

private theorem dot_arch (s : S) :
    dot s (P.arch 3) =
      s.a*(3*log P.A + (log 2 + log 3)) +
        s.b*(-3*(log P.A + 11/6 - eulerMascheroniConstant)) +
        s.c*(3^2/2 * tail 3 2) + s.d*(3^3/3 * tail 3 3) := by
  rw [← logs6]
  norm_num [dot, arch, Nat.factorial]

theorem rank_arch (hn : 0 < P.N) (hb : P.N ≤ 389) :
    dot rank (P.arch 3) ≤ 1.480 := by
  rw [dot_arch]
  simp only [rank]
  push_cast
  linarith only [log_A hn hb, gamma.1, tail2, tail3]

theorem lower_arch (hn : P.N = 389) :
    dot lower (P.arch 3) - mid ≤ -0.421 := by
  rw [dot_arch]
  simp only [lower, mid]
  push_cast
  linarith only [log_A' hn, gamma.1, logs2.1, logs3.2, tail2, tail3]

theorem upper_arch (hn : 0 < P.N) (hb : P.N ≤ 389) :
    dot upper (P.arch 3) + mid - cost ≤ -0.1959 := by
  rw [dot_arch]
  simp only [upper, mid, cost]
  push_cast
  linarith only [log_A hn hb, gamma.2, logs2.2, logs3.1, tail2, tail3]

/-! ### Truncation at 81 -/

private def err (j : ℕ) : ℚ :=
  (2:ℚ) * 9 / 81^3 * ((3:ℚ)^j / ((3:ℚ)-1/2)^(j+1)) *
  ∑ i ∈ range (j+1), (((3:ℚ)-1/2)*4.395)^i / (i.factorial:ℚ)

private def port (s : S) : ℚ :=
  |s.a| * err 0 + |s.b| * err 1 + |s.c| * err 2 + |s.d| * err 3

private theorem err_le (j : ℕ) : error 3 j 81 ≤ err j := by
  simp only [error, err]
  push_cast
  rw [show √(81:ℝ) = 9 by rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  have : 0 ≤ log 81 := le_trans (by norm_num) logs81.1
  have : 0 ≤ (3-1/2:ℝ) := by norm_num
  gcongr
  exact logs81.2

private theorem budget_le (s : S) : budget s ≤ port s := by
  simp only [budget, dot, port]
  push_cast
  gcongr <;> exact err_le _

theorem budgets : budget rank ≤ 0.007 ∧ budget lower ≤ 0.002 ∧ budget upper ≤ 0.0058 := by
  have h : port rank ≤ 0.007 ∧ port lower ≤ 0.002 ∧ port upper ≤ 0.0058 := by decide +kernel
  simp only [← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  exact ⟨(budget_le _).trans h.1, (budget_le _).trans h.2.1, (budget_le _).trans h.2.2⟩

theorem estimate_le {t : Nat.Primes → ℤ} (h : P.Bounds t) (s : S) :
    dot s (P.h 3) ≤ dot s (fun j => P.estimate 3 t j 81) + budget s := by
  have hh (a : ℚ) (j : ℕ) (hj : j ≤ 3) :
      a * P.h 3 j - a * P.estimate 3 t j 81 ≤ (|a| : ℚ) * error 3 j 81 := by
    rw [← mul_sub, Rat.cast_abs]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (h 3 j 81 (by decide) (by decide) ?_) (abs_nonneg _)
    have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    push_cast
    linarith only [hj',logs81.1]
  simp only [dot,budget]
  linear_combination hh s.a 0 (by decide) + hh s.b 1 (by decide) +
    hh s.c 2 (by decide) + hh s.d 3 (by decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score
