module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential estimates with slack -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter

def Grows (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃b⦄, a < b → ∀ᶠ n in atTop, |f n| ≤ Real.exp (b*n)

namespace Grows

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma bound (h : Grows f a) (hab : a < b) :
    ∀ᶠ n in atTop, f n ≤ Real.exp (b*n) :=
  (h hab).mono fun _ hx => (le_abs_self _).trans hx

lemma mono (h : Grows f a) (hab : a ≤ b) : Grows f b :=
  fun _ hc => h (hab.trans_lt hc)

lemma cover (h : Grows f a) (le : ∀ᶠ n in atTop, |g n| ≤ f n) : Grows g a := by
  intro b hb
  filter_upwards [le, h.bound hb] with n hn h' using hn.trans h'

lemma congr (h : Grows f a) (eq : ∀ᶠ n in atTop, g n = f n) : Grows g a := by
  intro b hb
  filter_upwards [eq, h hb] with n hn h'
  rwa [hn]

lemma e (a : ℝ) : Grows (fun n => Real.exp (a*n)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with n hn
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hb.le hn

lemma c (x : ℝ) : Grows (fun _ => x) 0 :=
  fun _ hb => (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).eventually
    (eventually_ge_atTop _)

lemma mul (h : Grows f a) (h' : Grows g b) :
    Grows (fun n => f n * g n) (a+b) := by
  intro d hd
  obtain ⟨r,hr,hr'⟩ := exists_between (show a < d-b by linarith)
  filter_upwards [h hr, h' (show b < d-r by linarith)] with n hn hn'
  rw [abs_mul]
  exact (mul_le_mul hn hn' (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add]; ring_nf)

lemma scale (h : Grows f a) (r : ℝ) : Grows (fun n => f n * r) a :=
  (h.mul (c r)).mono (by simp)

lemma div_const (h : Grows f a) (r : ℝ) : Grows (fun n => f n / r) a := by
  simpa only [div_eq_mul_inv] using h.scale r⁻¹

lemma scale_left (r : ℝ) (h : Grows f a) : Grows (fun n => r * f n) a :=
  ((c r).mul h).mono (by simp)

lemma add (h : Grows f a) (h' : Grows g b) :
    Grows (fun n => f n + g n) (max a b) := by
  intro d hd
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  filter_upwards [h (max_lt_iff.mp hr).1, h' (max_lt_iff.mp hr).2,
    ((e r).scale 2).bound hr'] with n hn hn' hd'
  exact (abs_add_le ..).trans ((add_le_add hn hn').trans (by linarith))

lemma sq (h : Grows f a) : Grows (fun n => f n ^ 2) (a+a) := by
  simpa only [pow_two] using h.mul h

lemma arg : Grows (fun n => n) 0 := by
  intro d hd
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  filter_upwards [eventually_ge_atTop 0, ((e r).div_const r).bound hr'] with n hn hd'
  rw [abs_of_nonneg hn]
  exact le_trans ((le_div_iff₀' hr).mpr (by linarith [Real.add_one_le_exp (r*n)])) hd'

lemma inv_arg : Grows (fun n => n⁻¹) 0 := by
  apply (c 1).cover
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hn

lemma div_arg (h : Grows f a) : Grows (fun n => f n / n) a := by
  simpa only [div_eq_mul_inv, add_zero] using h.mul inv_arg

open scoped Topology in
lemma vanish (h : Grows f a) (ha : a < 0) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  exact squeeze_zero_norm' (h hr) (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr'))

end Grows
end OAI.NumberTheory.Langlands.BlochKato.SR
