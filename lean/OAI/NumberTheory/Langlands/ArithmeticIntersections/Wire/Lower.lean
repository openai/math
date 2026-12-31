module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Split
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First variation of the mass inequality
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

open Real Filter
open scoped Topology

private def t (J : ℝ) := (J+1)⁻¹

private lemma compare_deriv {f g : ℝ → ℝ} {c e : ℝ}
    (hf : HasDerivAt f c 0) (hg : HasDerivAt g e 0)
    (he : f 0 = g 0) (h : ∀ᶠ J in atTop, f (t J) ≤ g (t J)) :
    c ≤ e := by
  have hp : ∀ᶠ J in atTop, 0 < t J := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with J hJ
    unfold t; positivity
  have ht : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_atTop_add_const_right _ 1 tendsto_id).inv_tendsto_atTop,
      hp.mono (fun _ h => h.ne')⟩
  refine le_of_tendsto_of_tendsto (hf.tendsto_slope.comp ht) (hg.tendsto_slope.comp ht) ?_
  filter_upwards [h,hp] with J hJ hp
  simp only [Function.comp_apply, slope_def_field, he, sub_zero]
  gcongr

private lemma exp_lin (A : ℝ) : HasDerivAt (fun x => exp (A*x)) A 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul A).exp

/-- The factor `(1+z)^(d-1)` in the derivative is relaxed to M, for
a simpler inequality. -/
private lemma variation (A B G z M : ℝ) (d : ℕ)
    (hA : 0 ≤ A) (hz : 0 ≤ z) (he : M = (1+z)^d)

    (h : ∀ᶠ J in atTop,
      M * exp (G*t J) + d*z * exp (A*t J) ≤
        d*z * exp (B*t J) + (1 + z * exp (A*t J))^d) :
    M * G ≤ d*z * B + (M-1) * (d*z * A) := by
  have bound : M * G + d*z * A ≤ d*z * B + d*(1+z)^(d-1)*(z*A) := by
    refine compare_deriv (g := fun t => d*z*exp (B*t) + (1+z*exp (A*t))^d)
      (((exp_lin G).const_mul M).add ((exp_lin A).const_mul (d*z))) ?_ ?_ h
    · apply HasDerivAt.fun_add ((exp_lin B).const_mul (d*z))
      simpa using! (((exp_lin A).const_mul z).const_add 1).pow d
    · simp [he, add_comm]
  have u : (1+z)^(d-1) ≤ M :=
    he ▸ pow_le_pow_right₀ (by linarith) (by omega)
  linarith only [bound,
    mul_le_mul_of_nonneg_left u (show 0 ≤ d*(z*A) by positivity)]

namespace Fare

variable {K : Type} [Field K]

/-- Put d for the alphabet size. We will take z just below 1/d, so
we lose little bounding the pieces with multiple departures separately. -/
lemma gain_le_v (p : Fare K) (α : Type) [Fintype α] [Nonempty α]
    (a : ℝ) (ha : 100 ≤ a) (hlog : logN α ≤ a) :
    gain * √a ≤ p.v α + (a - logN α) + 1 +
      Nat.card α * exp (-a) * (a + log 2) := by
  let d := Nat.card α
  let z := exp (-a)
  let μ : ℝ := d*z
  let L := d * log (1+z)
  let M := exp L
  let G := μ * (gain * √a) - L
  let A := a + log 2
  have hz : 0 < z := exp_pos _
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hμ : 0 < μ := mul_pos hd hz
  have he : M = (1+z)^d := by unfold M L; rw [exp_nat_mul, exp_log (by positivity)]
  have hM : 1 ≤ M := he ▸ one_le_pow₀ (by linarith)
  have hA : 0 ≤ A := add_nonneg (by linarith) (log_nonneg (by norm_num))
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply le_ciInf
  intro J₀
  let B := p.ask α J₀ + (a-logN α)
  have hB : 0 ≤ B := add_nonneg (p.ask_nonneg ..) (by linarith)
  have hv : M * G ≤ μ * B + (M-1) * (μ * A) := by
    refine variation A B G z M d hA hz.le he ?_
    filter_upwards [eventually_ge_atTop (√a), eventually_ge_atTop J₀] with J hJ hj
    have jn : 0 ≤ J := le_trans (sqrt_nonneg _) hJ
    have e : exp ((log 2 + -a*J) / (J+1)) = z * exp (A*t J) := by
      unfold z A t
      rw [← exp_add]
      congr 1; field_simp; ring
    have h := p.split_bound α a jn
    rw [e, ← mul_assoc] at h
    refine le_trans (add_le_add ?_ le_rfl) (h.trans (add_le_add ?_ le_rfl))
    · unfold M G t
      rw [← exp_add, exp_le_exp]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p.hop_lower J a ha hJ) hd.le) (by positivity))
      unfold L μ z
      field_simp
      ring
    · have em : ↑d*z = exp (logN α + -a) := by
        rw [exp_add, logN, exp_log hd]
      rw [em, ← exp_add, exp_le_exp]
      refine le_trans (div_le_div_of_nonneg_right
        (add_le_add (add_le_add (p.ask_anti α hj) le_rfl) le_rfl) (by positivity))
        (le_of_eq ?_)
      unfold B t
      field_simp
      ring
  have hL : L ≤ μ := by
    unfold L μ
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    linarith [log_le_sub_one_of_pos (show 0 < 1+z by positivity)]
  have hM' : M-1 ≤ M*μ := by
    have h : 1-μ ≤ exp (-L) := by linarith [add_one_le_exp (-L)]
    have e : M * exp (-L) = 1 := by unfold M; rw [← exp_add]; simp
    nlinarith only [e,h,hM]
  have hu : M * G ≤ M * (μ * B + μ * (μ * A)) := by
    rw [mul_add, ← mul_assoc M μ (μ * A)]
    exact hv.trans (add_le_add
      (le_mul_of_one_le_left (by positivity) hM)
      (mul_le_mul_of_nonneg_right hM' (by positivity)))
  have hu' := (mul_le_mul_iff_right₀ (show 0 < M by linarith)).mp hu
  have final : gain * √a ≤ B + 1 + μ * A := by
    unfold G at hu'
    apply (mul_le_mul_iff_right₀ hμ).mp
    linarith only [hu', hL]
  simp only [sub_le_iff_le_add]
  exact final

lemma v_lower_eventually (p : Fare K) :
    ∀ᶠ x : ℝ in atTop, ∀ α : Type, ∀ [Fintype α] [Nonempty α], logN α = x →
      gain/2 * √x ≤ p.v α := by
  let c := gain/4
  have hc : 0 < c := div_pos gain_pos (by norm_num)
  let C := 4/c^2 + 1
  have h : Tendsto (fun x => c*√x) atTop atTop := tendsto_sqrt_atTop.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 100, h.eventually (eventually_ge_atTop (1+C))]
    with x hx hbig
  change 1+C ≤ c*√x at hbig
  intro α _ _ eq
  let r := c*√x
  have hr : 0 ≤ r := by unfold r; positivity
  have hv := p.gain_le_v α (x+r) (by linarith) (by linarith)
  rw [eq, add_sub_cancel_left] at hv
  have hd : 0 < (Nat.card α : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have he : ↑(Nat.card α)*exp (-(x+r)) = (exp r)⁻¹ := by
    rw [← exp_neg, ← exp_log hd, ← logN, eq, ← exp_add]
    simp
  rw [he] at hv
  have sq : (r/2)^2 ≤ exp r := by
    conv_rhs => rw [show r = r/2 + r/2 by ring, exp_add]
    rw [sq]
    gcongr <;> linarith [add_one_le_exp (r/2)]
  have h₁ : x ≤ 4/c^2 * exp r := by
    unfold r at *
    field_simp
    nlinarith [sq_sqrt (show 0 ≤ x by linarith)]

  have ht : (exp r)⁻¹ * (x+r+log 2) ≤ C := by
    rw [← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
    unfold C
    linarith [add_one_le_exp r, log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hg := mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (show x ≤ x+r by linarith)) gain_pos.le
  dsimp only [r,c] at *
  linarith

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
