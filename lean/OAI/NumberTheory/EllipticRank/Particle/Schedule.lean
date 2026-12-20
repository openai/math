module
public import OAI.NumberTheory.EllipticRank.Particle.Clock
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

open Real

def schedule (p : ℝ) (n : ℕ) : Clock where
  e := 1/p^2
  M := exp p
  T := ⌈8*p^3⌉₊
  N := n*n
  r := n^6

variable {p : ℝ} {n : ℕ}

private theorem days (hp : 2 ≤ p) :
    2*exp p < (1 + 1/p^2)^⌈8*p^3⌉₊ := by
  have p0 : 0 < p := by linarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by positivity) (by positivity),log_exp]
  have ll : 1/(2*p^2) ≤ log (1+1/p^2) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    nlinarith
  calc
    log 2 + p < 4*p := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    _ = 8*p^3*(1/(2*p^2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) ll (by positivity) (by positivity)

theorem schedule_ok (hp : 2 ≤ p) (hn : 16 ≤ n) (hm : exp p ≤ n) : (schedule p n).OK := by
  have p0 : 0 < p := by linarith
  have pn : p ≤ n := by linarith [add_one_le_exp p]
  have sp : 3 ≤ n^6 := (by omega : 3 ≤ n).trans (Nat.le_self_pow (by decide) _)
  refine ⟨?_,sp,days hp⟩
  simp only [schedule]

  refine ⟨by positivity,by rw [div_le_iff₀ (by positivity)]; nlinarith,
    one_le_exp p0.le,by omega,?_,?_⟩
  · rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  · push_cast
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ (n:ℝ)^2 * ((n:ℝ)*((n:ℝ)*n)*(n:ℝ)) := by
        have : (16:ℝ) ≤ n := by exact_mod_cast hn
        gcongr
      _ = _ := by ring

private theorem factor (hp : 2 ≤ p) :
    (9:ℝ) + 20*⌈8*p^3⌉₊ ≤ p^11 := by
  have p0 : 0 < p := by linarith
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*p^3)
  have h3 : 1 ≤ p^3 := one_le_pow₀ (by linarith)
  calc
    _ ≤ 2^8*p^3 := by linarith
    _ ≤ p^8*p^3 := by gcongr
    _ = _ := by rw [←pow_add]

variable {k : ℕ} {t l : ℝ}

private theorem c_factor (ht : 1 ≤ t) (slow : 1000*k*t ≤ l) :
    (6*((9:ℝ) + 20*⌈8*(exp t)^3⌉₊)^(k+k) + 1)*k ≤ exp (l/16) := by
  have p2 : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have kt : (k:ℝ) ≤ k*t := le_mul_of_one_le_right (by positivity) ht
  have e : 1 ≤ exp (22*k*t) := one_le_exp (by positivity)
  have a : ((9:ℝ) + 20*⌈8*(exp t)^3⌉₊)^(k+k) ≤ exp (22*k*t) := by
    refine (pow_le_pow_left₀ (by positivity) (factor p2) _).trans_eq ?_
    rw [←pow_mul,←exp_nat_mul]; push_cast; ring_nf
  calc
    _ ≤ (7 * exp (22*k*t)) * k := by gcongr; linarith
    _ = exp (22*k*t) * (7*k) := by ring
    _ ≤ exp (22*k*t) * exp (7*k) := by gcongr; linarith [add_one_le_exp (7*(k:ℝ))]
    _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith

private theorem mass (ht : 1 ≤ t) (slow : 1000*k*t ≤ l)
    (hn : (n:ℝ) = exp (exp l)^k) :
    ((schedule (exp t) n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  simp only [Clock.span,schedule,Nat.cast_pow]
  rw [hn,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
  push_cast
  calc
    _ ≤ exp (l/16) * exp l := le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (c_factor ht slow) (exp_pos l).le)
    _ = _ := by rw [←exp_add]; ring_nf

private theorem core (hk : 1 ≤ k) (ht : 1 ≤ t) (slow : 1000*k*t ≤ l)
    (hn : (n:ℝ) = exp (exp l)^k) :
    (schedule (max 2 (exp t)) n).OK ∧
    ((schedule (max 2 (exp t)) n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  have hp : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have kr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have lge : 1000*t ≤ l := le_trans (by gcongr; linarith) slow
  have H : exp (exp l) ≤ n := by
    rw [hn]
    exact le_self_pow₀ (one_le_exp (exp_pos _).le) (by omega)
  rw [max_eq_right hp]
  refine ⟨schedule_ok hp ?_ ?_,mass ht slow hn⟩
  · have : (16:ℝ) ≤ n := by linarith [add_one_le_exp l,add_one_le_exp (exp l)]
    exact_mod_cast this
  · refine le_trans ?_ H
    rw [exp_le_exp,exp_le_exp]
    linarith

theorem scheduled (hk : 1 ≤ k) (H : ℕ)
    (h : ⌈exp (exp (exp (exp (1000*(k:ℝ)))))⌉₊ ≤ H) :
    let l := log (log H)
    let u := log (log l)
    let p := max 2 (exp (l/u))
    let n := H^k
    (schedule p n).OK ∧ ((schedule p n).span (k+k) : ℝ)*n ≤ exp (exp (17/16*l)) := by
  intro l u p n
  have down {x y : ℝ} (h : exp x ≤ y) : x ≤ log y ∧ exp (log y) = y :=
    ⟨by simpa using log_le_log (exp_pos _) h, exp_log ((exp_pos _).trans_le h)⟩
  obtain ⟨a,e⟩ := down (Nat.ceil_le.mp h)
  obtain ⟨b,f⟩ := down a
  change _ ≤ l at b
  change exp l = _ at f
  obtain ⟨c,g⟩ := down b
  obtain ⟨d,i⟩ := down c
  change _ ≤ u at d
  change exp u = _ at i
  have ul : u ≤ l := by linarith [add_one_le_exp u,add_one_le_exp (log l)]
  have pos : 0 < u := lt_of_lt_of_le (by positivity) d
  refine core hk ((one_le_div pos).mpr ul) ?_ ?_
  · rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm l]
    exact mul_le_mul_of_nonneg_right d (pos.le.trans ul)
  · unfold n
    rw [f,e,Nat.cast_pow]
