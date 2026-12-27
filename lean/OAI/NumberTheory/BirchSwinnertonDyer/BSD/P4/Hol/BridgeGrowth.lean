module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Asymptotic scales for the bridges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol

open Filter Asymptotics Real

lemma D_pos (n : ℕ) : 0 < D n := Real.exp_pos _

lemma one_le_D (n : ℕ) : 1 ≤ D n := Real.one_le_exp (by positivity)

lemma D_le_N (n : ℕ) : D n ≤ N n := Nat.le_ceil _

lemma N_pos (n : ℕ) : 0 < N n := Nat.ceil_pos.mpr (D_pos _)

lemma N_le (n : ℕ) : (N n : ℝ) ≤ 2 * D n :=
  (Nat.ceil_lt_add_one (D_pos n).le).le.trans (by linarith [one_le_D n])

def wD (n : ℕ) : ℚ := 1 / (N n : ℚ)^50

lemma wD_pos (n : ℕ) : 0 < wD n :=
  div_pos one_pos (pow_pos (by exact_mod_cast N_pos n) _)

lemma tendsto_log_pow_nat {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => log n ^ k) atTop atTop :=
  (tendsto_pow_atTop hk).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_D : Tendsto D atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_log_pow_nat (by decide : 4 ≠ 0))

lemma tendsto_N : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp tendsto_D

section compare

lemma exp_pow_bound {I : Type*} {F : Filter I} {f g : I → ℝ}
    (h : f =o[F] g) (hg : Tendsto g F atTop) (C : ℝ) (k : ℕ) :
    ∀ᶠ i in F, C * exp (f i)^k ≤ exp (g i) := by
  have hconst : (fun _ => C) =o[F] g :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hg))
  filter_upwards [(hconst.add (h.const_mul_left (k : ℝ))).eventuallyLE,
    hg.eventually (eventually_ge_atTop 0)] with i hi h₀
  rw [Real.norm_of_nonneg h₀] at hi
  rw [← exp_nat_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show C ≤ exp C by linarith [add_one_le_exp C])
    (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr ((le_norm_self _).trans hi)

lemma exp_log_pow_bound {a b : ℕ} (h : a < b) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * exp (log n ^ a)^k ≤ exp (log n ^ b) :=
  exp_pow_bound ((isLittleO_pow_pow_atTop_of_lt h).comp_tendsto
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    (tendsto_log_pow_nat (by omega)) C k

lemma exp_log_pow_bound_rpow (a : ℕ) {r : ℝ} (hr : 0 < r) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * exp (log n ^ a)^k ≤ exp ((n:ℝ)^r) := by
  have h := isLittleO_log_rpow_rpow_atTop (a : ℝ) hr
  simp only [rpow_natCast] at h
  exact exp_pow_bound (h.comp_tendsto tendsto_natCast_atTop_atTop)
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop) C k

end compare

lemma pow_le_D (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k ≤ D n := by
  filter_upwards [exp_log_pow_bound (by decide : 1 < 4) C k, eventually_gt_atTop 0]
    with n h h₀
  rw [pow_one, exp_log (by positivity)] at h
  exact h

lemma D_pow_le_exp_rpow (C : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, C * D n^k ≤ exp ((n:ℝ)^r) :=
  exp_log_pow_bound_rpow 4 hr C k

lemma D_pow_le_exp_shortScale (C : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, C * D n^k ≤ exp (shortScale n) :=
  exp_log_pow_bound (by decide : 4 < 5) C k

lemma D_pow_le_exp_sqrt (C : ℝ) (k : ℕ) : ∀ᶠ n in atTop, C * D n^k ≤ exp (√n) := by
  simp only [sqrt_eq_rpow]
  exact D_pow_le_exp_rpow _ _ (by norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol
