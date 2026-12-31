module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pick
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tame bill recursion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Lane

open Filter
open scoped Topology

structure Good (b : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ b j
  mono : Monotone b

def L (n : ℕ) : ℝ := 2^n

theorem one_le (n : ℕ) : 1 ≤ L n := one_le_pow₀ (by norm_num)
theorem pos (n : ℕ) : 0 ≤ L n := zero_le_one.trans (one_le n)

def carry (A : ℕ → ℝ) (K n : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  A j * min (r j) (exp (-402*L n) * r (j+K))

def cost (A : ℕ → ℝ) (n : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  A j * exp (200*L n) * r j

def bill (A : ℕ → ℝ) (K : ℕ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b
  | n+1 => carry A K n (bill A K b n)

variable {A b : ℕ → ℝ}

theorem Good.carry (ha : Good A) (hb : Good b) (K n : ℕ) :
    Good (Lane.carry A K n b) where
  nonneg _ := mul_nonneg (ha.nonneg _) (le_min (hb.nonneg _)
    (mul_nonneg (Real.exp_pos _).le (hb.nonneg _)))
  mono _ _ h := mul_le_mul (ha.mono h) (min_le_min (hb.mono h)
    (mul_le_mul_of_nonneg_left (hb.mono (by omega)) (Real.exp_pos _).le))
    (le_min (hb.nonneg _) (mul_nonneg (Real.exp_pos _).le (hb.nonneg _))) (ha.nonneg _)

theorem good_bill (ha : Good A) (hb : Good b) (K n : ℕ) : Good (bill A K b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact ha.carry ih ..

private theorem crude (ha : Good A) (K n j : ℕ) :
    bill A K b n j ≤ A j^n * b j := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ((min_le_left ..).trans ih) (ha.nonneg _)

def rate (A : ℕ → ℝ) (K j n : ℕ) : ℝ :=
  exp (201-L n) * A (j+K)^n

theorem paid (ha : Good A) (hb : Good b) (K n j : ℕ) :
    exp (200*L n) * bill A K b n j ≤ rate A K j n * b (j+K) := by
  cases n with
  | zero =>
    norm_num [L, rate, bill]
    exact mul_le_mul_of_nonneg_left (hb.mono (by omega)) (Real.exp_pos _).le
  | succ n =>
    calc
      _ ≤ exp (200*L (n+1)) * (A (j+K) *
          (exp (-402*L n) * (A (j+K)^n * b (j+K)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply le_trans (mul_le_mul_of_nonneg_left ((min_le_right ..).trans
          (mul_le_mul_of_nonneg_left (crude ha _ _ _) (Real.exp_pos _).le)) (ha.nonneg _))
        have := ha.nonneg (j+K)
        have := hb.nonneg (j+K)
        exact mul_le_mul_of_nonneg_right (ha.mono (by omega)) (by positivity)

      _ = exp (200*L (n+1) + -402*L n) * A (j+K)^(n+1) * b (j+K) := by
        rw [Real.exp_add]; ring
      _ ≤ _ := by
        unfold rate
        have := ha.nonneg (j+K)
        have := hb.nonneg (j+K)
        gcongr
        unfold L; rw [pow_succ]; linarith

theorem rate_nn (ha : Good A) (K j n : ℕ) : 0 ≤ rate A K j n :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (ha.nonneg _) n)

theorem summable (ha : Good A) (K j : ℕ) : Summable (rate A K j) := by
  have ht : Tendsto (fun n => exp (-L n) * A (j+K)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (show Tendsto L atTop atTop from tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num))).mul_const (A (j+K)))
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [Real.norm_of_nonneg (rate_nn ha ..), Real.norm_of_nonneg (rate_nn ha ..)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (rate_nn ha ..))
  rw [rate, rate, show 201 - L (n+1) = -L n + (201-L n) by unfold L; ring,
    Real.exp_add]; ring

def pool (A : ℕ → ℝ) (K j : ℕ) : ℝ := A j * ∑' n, rate A K j n

theorem pool_nn (ha : Good A) (K j) : 0 ≤ pool A K j :=
  mul_nonneg (ha.nonneg _) (tsum_nonneg (rate_nn ha _ _))

theorem pool_bound (ha : Good A) (hb : Good b) (K j : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, cost A n (bill A K b n) j ≤ pool A K j * b (j+K) := by
  simp_rw [cost, pool, mul_assoc]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (ha.nonneg _)
  apply le_trans (Finset.sum_le_sum fun n _ => paid ha hb K n j)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((summable ha ..).sum_le_tsum S (fun n _ => rate_nn ha _ _ n)) (hb.nonneg _)

theorem limit (ha : Good A) (hb : Good b) (K j : ℕ) :
    Tendsto (fun n => bill A K b n j) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (good_bill ha hb K n).nonneg j)
    (fun n => le_trans ?_ (paid ha hb K n j)) ?_
  · exact le_mul_of_one_le_left ((good_bill ha hb K n).nonneg j)
      (Real.one_le_exp (mul_nonneg (by norm_num) (pos _)))
  simpa using ((summable ha K j).tendsto_atTop_zero.mul_const (b (j+K)))

end Lane
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
