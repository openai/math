module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale
import Mathlib.Tactic.LinearCombination

/-! Small scale quantities, square roots and comparisons. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.Ad.Macro

variable {I : Type} (e : Macro I) {f g h : I → ℝ}

lemma scale_small_iff :
    (e.scale f).Small ↔ ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in e.filter, |f i| ≤ B * (e.s i).r := by
  constructor
  · intro hs
    let x := (e.scale f).real
    have h : e.scale f = ↑x := hs.ofReal_real.symm
    refine ⟨|x|+1, by positivity, ?_⟩
    filter_upwards [(e.scale_eq_ofReal.mp h).abs.eventually_lt_const (lt_add_one _)] with i hi
    rw [abs_div, abs_of_pos (e.s i).r_pos, div_lt_iff₀ (e.s i).r_pos] at hi
    exact hi.le
  · rintro ⟨B, -, h⟩
    apply Dim.small_of_bounds (s := -B) (t := B)
    · dscale
      filter_upwards [h] with i hi
      rw [neg_mul]
      exact (abs_le.mp hi).1
    · dscale
      filter_upwards [h] with i hi
      exact (abs_le.mp hi).2

lemma dense_small_iff :
    (e.dense f).Small ↔ ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in e.filter, |f i| ≤ B * (e.s i).r := by
  simp only [dense, e.full.scale_small_iff, e.eventually_full_iff, full_s, eventually_const]

lemma scale_sq_eventually (hf : (e.scale fun i => f i^2).Small) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in e.filter, f i ≤ B * √(e.s i).r := by
  obtain ⟨B,b,h⟩ := e.scale_small_iff.mp hf
  refine ⟨√B, by positivity, h.mono fun i hi => ?_⟩
  rw [← Real.sqrt_mul b.le]
  exact Real.le_sqrt_of_sq_le (abs_le.mp hi).2

lemma dense_sq_eventually (hf : (e.dense fun i => f i^2).Small) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in e.filter, f i ≤ B * √(e.s i).r := by
  simpa only [e.eventually_full_iff, full_s, eventually_const] using
    e.full.scale_sq_eventually (f := fun i => f i.1) hf

/-- A square comparison up to an additive error of negligible square scale. -/
lemma scale_sq_le
    (hg : (e.scale fun i => g i^2).Small)
    (hh : (e.scale fun i => h i^2) = 0)
    (hf : ∀ᶠ i in e.filter, |f i| ≤ |g i| + |h i|) :
    e.scale (fun i => f i^2) ≤ e.scale (fun i => g i^2) := by
  refine Dim.le_of_eps_smul hg fun ε he => ?_
  suffices e.scale (fun i => f i^2) ≤
      e.scale (fun i => g i^2) + ε • e.scale (fun i => g i^2)
      + (1 + ε⁻¹) • e.scale (fun i => h i^2) by simpa [hh]
  dscale
  filter_upwards [hf] with i hi
  rw [← sq_abs (f i), ← sq_abs (h i), ← sq_abs (g i)]
  apply (pow_le_pow_left₀ (abs_nonneg _) hi _).trans
  apply le_of_mul_le_mul_left _ he
  linear_combination sq_nonneg (ε*|g i| - |h i|) - |h i|^2 * mul_inv_cancel₀ he.ne'

lemma dense_sq_le
    (hg : (e.dense fun i => g i^2).Small)
    (hh : (e.dense fun i => h i^2) = 0)
    (hf : ∀ᶠ i in e.filter, |f i| ≤ |g i| + |h i|) :
    e.dense (fun i => f i^2) ≤ e.dense (fun i => g i^2) :=
  e.full.scale_sq_le (f := fun i => f i.1) (g := fun i => g i.1)
    (h := fun i => h i.1) hg hh (e.eventually_fst.mpr hf)

lemma scale_sq_congr
    (hg : (e.scale fun i => g i^2).Small)
    (h : e.scale (fun i => (f i - g i)^2) = 0) :
    e.scale (fun i => f i^2) = e.scale (fun i => g i^2) := by
  have h₁ : e.scale (fun i => f i^2) ≤ e.scale (fun i => g i^2) :=
    e.scale_sq_le (h := fun i => f i - g i) hg h (.of_forall fun i => by
      simpa using abs_add_le (g i) (f i - g i))
  refine h₁.antisymm (e.scale_sq_le (h := fun i => f i - g i)
    (hg.of_nonneg_le (e.scale_nonneg (.of_forall fun _ => sq_nonneg _)) h₁) h ?_)
  exact .of_forall fun i => by simpa using abs_sub (f i) (f i - g i)

lemma dense_sq_congr
    (hg : (e.dense fun i => g i^2).Small)
    (h : e.dense (fun i => (f i - g i)^2) = 0) :
    e.dense (fun i => f i^2) = e.dense (fun i => g i^2) :=
  e.full.scale_sq_congr (f := fun i => f i.1) (g := fun i => g i.1) hg h

/-- Constant-factor overhead may be absorbed by increasing an exponential rate. -/
lemma boost_rate (M : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ i in e.filter, M * Real.exp (a*(e.s i).k) ≤ Real.exp (b*(e.s i).k) := by
  have ht : Tendsto (fun i => (b-a)*(e.s i).k) e.filter atTop :=
    (tendsto_natCast_atTop_atTop.comp e.large).const_mul_atTop (sub_pos.mpr h)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop M)] with i hi
  change M ≤ Real.exp ((b-a)*(e.s i).k) at hi
  apply (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

/-- Optimizing a logarithmic estimate. -/
lemma boost_log {k A C E f : ℝ}
    (hk : 1 ≤ k) (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : ∀ L : ℝ, 0 ≤ L →
      f ≤ C * (1+L) * (E + Real.exp (-L)*Real.exp (A*k)^2)) :
    f ≤ (C * (2 + 2*A)) * (E*k + 1) := by
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  apply (h ((1+2*A)*k) (by positivity)).trans
  rw [sq, ← Real.exp_add, ← Real.exp_add,
    show -((1+2*A)*k) + (A*k + A*k) = -k by ring]

  have h₁ : k*Real.exp (-k) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  linear_combination C * (E + Real.exp (-k)) * hk + C * (2+2*A) * h₁

lemma boost_log_scale {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg : e.scale (fun i => g i * (e.s i).k) = 0)
    (h : ∀ᶠ i in e.filter, 0 ≤ g i ∧ 0 ≤ f i ∧
      ∀ L : ℝ, 0 ≤ L →
        f i ≤ C * (1+L) * (g i + Real.exp (-L)*Real.exp (A*(e.s i).k)^2)) :
    e.scale f = 0 := by
  refine le_antisymm ?_ (e.scale_nonneg (h.mono fun _ hi => hi.2.1))
  calc
    _ ≤ e.scale (fun i => (C * (2 + 2*A)) * (g i * (e.s i).k + 1)) :=
      e.scale_mono (h.mono fun i hi => boost_log
        (by exact_mod_cast (e.s i).hk) hA hC hi.1 hi.2.2)
    _ = 0 := by rw [e.scale_smul, e.scale_add, hg, scale_const, add_zero, smul_zero]

lemma scale_log_two_steps : e.scale (fun i => Nat.log 2 (e.s i).k * Real.log 2) = 1 := by
  apply le_antisymm
  · dscale
    apply Eventually.of_forall; intro i
    have : (e.s i).k ≠ 0 := Nat.ne_of_gt (e.s i).hk
    apply le_trans _ (le_max_right _ _)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 this)
  · rw [← add_zero (e.scale _), ← e.scale_const (Real.log 2)]
    dscale
    filter_upwards [e.tendsto_r.eventually (eventually_gt_atTop 1)] with i hi
    unfold World.r at hi ⊢
    rw [max_eq_right ((lt_max_iff.mp hi).resolve_left (lt_irrefl _)).le]
    have h : 0 < ((e.s i).k : ℝ) := by exact_mod_cast (e.s i).hk
    calc
      _ ≤ Real.log (2 ^ (Nat.log 2 (e.s i).k).succ) := Real.log_le_log h
        (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)
      _ = _ := by rw [Real.log_pow, Nat.cast_succ, add_mul, one_mul]

lemma dense_log_two_steps : e.dense (fun i => Nat.log 2 (e.s i).k * Real.log 2) = 1 :=
  e.full.scale_log_two_steps

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
