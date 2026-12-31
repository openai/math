module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLT
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Tilted convolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff


open Real MeasureTheory Filter
open scoped Topology

variable {a δ : ℝ} {g : ℝ → ℂ}

/-- Preserving rapid tilted classes via convolution on the left. -/
theorem rapid_conv (hp : LaplaceIntegrable g ((a+δ : ℝ) : ℂ))
    (hm : LaplaceIntegrable g ((a-δ : ℝ) : ℂ)) (hd : 0 < δ)
    {f : ℝ → ℂ} (hf : Rapid (tilt a δ) f) :
    Rapid (tilt a δ) (fun x => ∫ y, g y * f (x-y)) := by
  let w := tilt a δ
  have cw : Continuous w := by unfold w tilt cone; fun_prop
  let b y := exp ((a+δ)*y) * ‖g y‖ + exp ((a-δ)*y) * ‖g y‖
  have hb : Integrable b :=
    (laplaceIntegrable_iff.mp hp).2.add (laplaceIntegrable_iff.mp hm).2
  have bw (y) : exp (w y) * ‖g y‖ ≤ b y := by
    unfold b w tilt cone
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, ← add_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [abs_of_nonpos h, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    exact le_add_of_nonneg_left (by positivity)
  have bp (y) : 0 ≤ b y := by unfold b; positivity
  let F k x y := g y * iteratedDeriv k f (x-y)
  have meas k x : AEStronglyMeasurable (F k x) := hp.aestronglyMeasurable.mul
    (((hf.derivative k).smooth.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have sub (x y) : -w (x-y) ≤ w y - w x := by
    have h : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
    unfold w tilt cone
    nlinarith
  let c j := rapidSize w j f
  have bd {k j} (hk : k ≤ j) (x y) : ‖F k x y‖ ≤ b y * c j * exp (-w x) := by
    have := hf.nonneg j
    unfold F
    rw [norm_mul]
    calc
      _ ≤ ‖g y‖ * (exp (w y-w x) * c j) := mul_le_mul_of_nonneg_left
        (((hf.bound j).deriv_le hk _).trans
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub x y)) this)) (norm_nonneg _)
      _ = (exp (w y) * ‖g y‖) * c j * exp (-w x) := by rw [sub_eq_add_neg, exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bw y) this) (exp_pos _).le
  have integr k x : Integrable (F k x) :=
    ((hb.mul_const (c k)).mul_const _).mono' (meas k x)
      (Eventually.of_forall (bd le_rfl x))
  have chain : ChainJet (fun k x => ∫ y, F k x y) := by
    intro k x₀
    have hs : {x | w x₀ - 1 ≤ w x} ∈ 𝓝 x₀ :=
      cw.continuousAt.eventually (le_mem_nhds (by linarith))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall (meas k)) (integr k x₀) (meas (k+1) x₀) ?_
      ((hb.mul_const (c (k+1))).mul_const (exp (-(w x₀-1)))) ?_).2
    · exact Eventually.of_forall fun y x hx => (bd le_rfl x y).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx))
          (mul_nonneg (bp _) (hf.nonneg _)))
    · refine Eventually.of_forall fun y x _ => ?_
      simpa only [one_smul] using!
        ((chainJet_iteratedDeriv hf.smooth k (x-y)).scomp x
          ((hasDerivAt_id' x).sub_const y)).const_mul (g y)
  rw [show (fun x => ∫ y, g y * f (x-y)) = fun x => ∫ y, F 0 x y by simp [F]]
  intro j
  refine ⟨(∫ y, b y * c j), chain.bound (fun k hk x => ?_)⟩
  have le := norm_integral_le_of_norm_le (((hb.mul_const (c j)).mul_const _))
    (Eventually.of_forall (bd hk x))
  rw [integral_mul_const, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm] at le
  exact le

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
