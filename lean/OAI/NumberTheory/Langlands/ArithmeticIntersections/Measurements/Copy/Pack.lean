module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Radix coding and asymptotic rate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter
open scoped ENNReal Topology

variable {B n : ℕ}

def pack (B : ℕ) (x : Fin n → ℤ) : ℤ := ∑ i, B^i.val * x i

lemma pack_step (x : Fin (n+1) → ℤ) :
    pack B x = x 0 + B * pack B (fun i : Fin n => x i.succ) := by
  simp [pack,Fin.sum_univ_succ,pow_succ',mul_assoc,Finset.mul_sum]

lemma pack_abs (x : Fin n → ℤ) (hx : ∀ i, |x i| < B) :
    |pack B x| < (B : ℤ)^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_step,pow_succ']
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    refine (add_lt_add_of_lt_of_le (hx 0) (mul_le_mul_of_nonneg_left
      (Int.le_sub_one_of_lt (ih _ (fun i => hx _))) (Int.natCast_nonneg _))).trans_eq ?_
    ring

lemma zero_dvd {x y : ℤ} (h : y ∣ x) (hx : |x| < y) : x = 0 := by
  by_contra e
  exact hx.not_ge (Int.le_of_dvd (abs_pos.mpr e) (by rcases abs_choice x with g|g <;> simpa [g]))

lemma zero_pack (hb : B ≠ 0) (x : Fin n → ℤ) (hx : ∀ i, |x i| < B)
    (h : pack B x = 0) : ∀ i, x i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack_step] at h
    have h0 : x 0 = 0 := by
      refine zero_dvd ?_ (hx 0)
      rw [eq_neg_of_add_eq_zero_left h]
      simp
    rw [h0,zero_add,mul_eq_zero_iff_left (by exact_mod_cast hb)] at h
    exact fun i => Fin.cases h0 (ih _ (fun j => hx _) h) i

variable {p : ℕ} [Fact p.Prime]

lemma unpack (hb : B ≠ 0) {m l : ℕ} (hl : B^n ≤ p^l) (x y : Fin n → ℤ)
    (hxy : ∀ i, |x i - y i| < (p : ℤ)^m * B)
    (hr : ∀ i, (x i : ZMod (p^m)) = y i)
    (hp : (pack B x : ZMod (p^(m+l))) = pack B y) (i : Fin n) : x i = y i := by
  have h i : (p : ℤ)^m ∣ x i - y i := by
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,hr,sub_self]
  choose z hz using h
  have pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pow := pow_pos pos m
  have hb' i : |z i| < B := by
    have g := hxy i
    rwa [hz,abs_mul,abs_of_pos pow,mul_lt_mul_iff_right₀ pow] at g
  have eq : pack B x - pack B y = (p : ℤ)^m * pack B z := by
    simp only [pack,← Finset.sum_sub_distrib,← mul_sub,hz,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, pow_add, eq, mul_dvd_mul_iff_left pow.ne'] at hp
  have hz' := zero_dvd hp ((pack_abs z hb').trans_le (by exact_mod_cast hl))
  rw [← sub_eq_zero,hz,zero_pack hb z hb' hz',mul_zero]

lemma log_pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def rate (p B : ℕ) : ℝ := Real.log B / Real.log p

lemma rate_nonneg (p B : ℕ) [Fact p.Prime] : 0 ≤ rate p B := by
  refine div_nonneg ?_ (log_pos p).le
  by_cases hb : B = 0
  · simp [hb]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)

lemma pow_rate (hb : B ≠ 0) (n : ℕ) : B^n ≤ p^⌈n * rate p B⌉₊ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,Nat.cast_pow,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,← div_le_iff₀ (log_pos p),mul_div_assoc]
  exact Nat.le_ceil _

lemma amplify {x y z : ℝ≥0∞} (hz : z ≠ ∞) (h : ∀ n : ℕ, n*x ≤ n*y+z) : x ≤ y := by
  rw [← add_zero y, ← ENNReal.div_top (a:=z)]
  refine ge_of_tendsto (tendsto_const_nhds.add (ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hz))) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by positivity
  rw [← ENNReal.mul_le_mul_iff_right hn0 (by simp),mul_add, ENNReal.mul_div_cancel hn0 (by simp)]
  exact h n

lemma rate_bound (hb : B ≠ 0) (m : ℕ) {x d : ℝ≥0∞} (hd : d ≠ ∞)
    (h : ∀ n l : ℕ, B^n ≤ p^l → n*x ≤ (m+l)*d) :
    x ≤ ENNReal.ofReal (rate p B) * d := by
  refine amplify (z := (1+m)*d) (ENNReal.mul_ne_top (by simp) hd) fun n => ?_
  refine (h n _ (pow_rate hb n)).trans ?_
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_left
  have pos := mul_nonneg (Nat.cast_nonneg n) (rate_nonneg p B)
  have k := ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one pos).le
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_add pos zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at k
  rw [add_comm m.cast,← add_assoc]; exact add_le_add_left k _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
