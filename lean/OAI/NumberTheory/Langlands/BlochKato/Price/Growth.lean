module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A growth lemma for multiplicative prices on positive semirings

Monotonicity under addition of a summand and a coarse triangle bound imply
the exact soft law. Indeed, apply both bounds to all binomial expansions.
The losses are only polynomial (sum binomial terms in balanced order).
First compare with dyadics to price natural numbers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology

namespace Growth

variable {R : Type} [CommSemiring R]

structure Good (h : R →*₀ ℝ) : Prop where
  nn (x) : 0 ≤ h x
  mono (x y) : h x ≤ h (x+y)
  bound : ∃ B, ∀ x y, h (x+y) ≤ B * max (h x) (h y)

private lemma root {x y : ℝ} (hy : 0 ≤ y) (B : ℝ) (k : ℕ)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ B * (n:ℝ) ^ k * y ^ n) : x ≤ y := by
  by_contra! lt
  have pos : 0 < x := hy.trans_lt lt
  have e : |y / x| < 1 := by
    rwa [abs_of_nonneg (by positivity), div_lt_one pos]
  have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k e).const_mul B
  rw [mul_zero] at t
  apply not_le_of_gt zero_lt_one (ge_of_tendsto t _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow,← mul_assoc,← mul_div_assoc,le_div_iff₀ (pow_pos pos n),one_mul]
  exact h n hn

private lemma interchange {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (d : ℝ) :
    (x ^ n) ^ d = (x ^ d) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

variable {h : R →*₀ ℝ}

private lemma nat_mono (g : Good h) {m n : ℕ} (le : m ≤ n) : h m ≤ h n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using g.mono (m:R) (k:R)

private lemma exponent (g : Good h) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ n : ℕ, 0 < n → h n = (n:ℝ) ^ d := by
  have one : 1 ≤ h 2 := by simpa using nat_mono g (show 1 ≤ 2 by decide)
  let d := Real.log (h 2) / Real.log 2
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg one) pos.le
  have e : (2:ℝ)^d = h 2 := by
    unfold d
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ pos.ne',
      Real.exp_log (zero_lt_one.trans_le one)]
  refine ⟨d,hd, fun n hn => ?_⟩
  have bounds (m : ℕ) :
      h n ^ m ≤ h 2 * ((n:ℝ) ^ d) ^ m ∧ ((n:ℝ) ^ d) ^ m ≤ h 2 * h n ^ m := by
    have l := Nat.pow_log_le_self 2 (pow_pos hn m).ne'
    have u := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^m)).le
    let cmp {i j : ℕ} (h : i ≤ j) := Real.rpow_le_rpow (by positivity)
      (show (i:ℝ) ≤ j by exact_mod_cast h) hd
    have a := nat_mono g l
    have b := nat_mono g u
    have c := cmp l
    have f := cmp u
    push_cast at a b c f
    simp only [map_pow] at a b
    rw [interchange (by positivity),interchange (by positivity),e] at c f
    rw [pow_succ'] at f b
    exact ⟨b.trans (mul_le_mul_of_nonneg_left c (g.nn _)),
      f.trans (mul_le_mul_of_nonneg_left a (g.nn _))⟩
  exact le_antisymm (root (by positivity) (h 2) 0 (fun m _ => by simpa using (bounds m).1))
    (root (g.nn _) (h 2) 0 (fun m _ => by simpa using (bounds m).2))

private lemma balanced {B : ℝ} (nn : 0 ≤ B)
    (add : ∀ x y, h (x+y) ≤ B * max (h x) (h y))
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (f : ℕ → R) (n : ℕ) (le : n ≤ 2 ^ k)
    (small : ∀ i < n, h (f i) ≤ T) :
    h (∑ i ∈ Finset.range n, f i) ≤ B ^ k * T := by
  induction k generalizing f n with
  | zero =>
    have : n = 0 ∨ n = 1 := by rw [pow_zero] at le; omega
    rcases this with rfl|rfl
    · simpa using hT
    · simpa using small 0 (by decide)
  | succ k ih =>
    rw [pow_succ] at le
    obtain ⟨a,b,ha,hb,rfl⟩ : ∃ a b, a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ n = a + b :=
      ⟨n / 2,n - n / 2,by omega, by omega, by omega⟩
    rw [Finset.sum_range_add,pow_succ',mul_assoc]
    refine (add _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) nn)
    · exact ih f a ha fun i hi => small i (by omega)
    · exact ih _ b hb fun i hi => small _ (by omega)

private def term (x y : R) (n i : ℕ) : R :=
  x ^ i * y ^ (n-i) * n.choose i

private lemma lower (g : Good h) (x y) (n i : ℕ) (hi : i ≤ n) :
    h (term x y n i) ≤ h (x+y) ^ n := by
  rw [← map_pow,add_pow,
    ← Finset.add_sum_erase _ _ (show i ∈ Finset.range (n+1) by simpa)]
  exact g.mono _ _

private lemma upper (g : Good h) {x y} {T : ℝ} (nn : 0 ≤ T)
    (small : ∀ n i : ℕ, i ≤ n → h (term x y n i) ≤ T ^ n) :
    h (x+y) ≤ T := by
  obtain ⟨B,bound⟩ := g.bound
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B (show (1:ℝ) < 2 by norm_num)
  have add (u v) := (bound u v).trans (mul_le_mul_of_nonneg_right hk.le
    ((g.nn _).trans (le_max_left _ _)))
  refine root nn (2 ^ k) k (fun n hn => ?_)
  rw [← map_pow,add_pow]
  have le := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  refine (balanced (by positivity) add (pow_nonneg nn n) _ _ _ le
    (fun i hi => small n i (by omega))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg nn n)
  rw [pow_succ',← pow_mul,mul_comm k,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne') k)
    (by positivity)

private lemma real_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n i : ℕ) (hi : i ≤ n) :
    term x y n i ≤ (x+y) ^ n := by
  rw [add_pow]
  exact Finset.single_le_sum (f := term x y n)
    (fun _ _ => by unfold term; positivity) (by simpa)

private lemma real_upper {x y T : ℝ} (nn : 0 ≤ T)
    (small : ∀ n i : ℕ, i ≤ n → term x y n i ≤ T ^ n) :
    x + y ≤ T := by
  refine root nn 2 1 (fun n hn => ?_)
  rw [add_pow,pow_one]
  refine (Finset.sum_le_sum (fun i hi => small n i (by simpa using hi))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast show n+1 ≤ 2*n by omega)
    (pow_nonneg nn n)

lemma Good.soft_law (g : Good h) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ x y, h (x+y) = soft d (h x) (h y) := by
  obtain ⟨d,hd,e⟩ := exponent g
  refine ⟨d,hd, fun x y => ?_⟩
  rw [soft]
  split
  next dz =>
    refine le_antisymm (upper g ((g.nn _).trans (le_max_left _ _)) ?_)
      (max_le (g.mono _ _) (by rw [add_comm]; exact g.mono _ _))
    intro n i hi
    rw [term,map_mul,map_mul,map_pow,map_pow,e _ (Nat.choose_pos hi),dz,Real.rpow_zero,mul_one]
    conv_rhs => rw [← Nat.add_sub_of_le hi, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (g.nn _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (g.nn _) (le_max_right _ _) _)
      (pow_nonneg (g.nn _) _) (pow_nonneg ((g.nn _).trans (le_max_left _ _)) _)
  next dz =>
    let a := h x ^ d⁻¹
    let b := h y ^ d⁻¹
    have ha : 0 ≤ a := Real.rpow_nonneg (g.nn _) _
    have hb : 0 ≤ b := Real.rpow_nonneg (g.nn _) _
    have inv (z) : (h z ^ d⁻¹) ^ d = h z := by
      rw [← Real.rpow_mul (g.nn _), inv_mul_cancel₀ dz, Real.rpow_one]
    have et (n i : ℕ) (hi : i ≤ n) : h (term x y n i) = (term a b n i) ^ d := by
      rw [term,map_mul,map_mul,map_pow,map_pow,e _ (Nat.choose_pos hi),term,
        Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
        interchange ha,interchange hb,inv,inv]
    have nn (n i) : 0 ≤ term a b n i := by unfold term; positivity
    change _ = (a+b)^d
    apply le_antisymm
    · refine upper g (by positivity) (fun n i hi => ?_)
      rw [et n i hi,← interchange (by positivity)]
      exact Real.rpow_le_rpow (nn _ _) (real_lower ha hb n i hi) hd
    · conv_rhs => rw [← inv]
      refine Real.rpow_le_rpow (by positivity)
        (real_upper (Real.rpow_nonneg (g.nn _) _) (fun n i hi => ?_)) hd
      rw [← Real.rpow_le_rpow_iff (nn _ _)
        (pow_nonneg (Real.rpow_nonneg (g.nn _) _) _) (lt_of_le_of_ne hd (Ne.symm dz)),
        ← et n i hi,interchange (Real.rpow_nonneg (g.nn _) _),inv]
      exact lower g x y n i hi

end Growth

end OAI.NumberTheory.Langlands.BlochKato.Price
