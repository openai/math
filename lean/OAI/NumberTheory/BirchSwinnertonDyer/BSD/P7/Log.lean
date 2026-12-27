module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Filter Set Common Common.Euler
open scoped ComplexOrder Topology ContDiff

public section

structure IsLog (L f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f {z | 0 < z.re}
  exp_eq {z : ℂ} : 1/2 < z.re → Complex.exp (f z) = L z
  tendsto : Tendsto (fun x : ℝ => f x) atTop (𝓝 0)
  growth (δ : ℝ) : 0 < δ → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ z : ℂ, δ ≤ z.re → ‖f z‖ ≤ C * (1 + ‖z‖) ^ k

namespace IsLog

variable {L L' f g : ℂ → ℂ} (hf : IsLog L f)
include hf

theorem congr (h : ∀ z : ℂ, 1/2 < z.re → L z = L' z) : IsLog L' f :=
  {hf with exp_eq := fun hz => (hf.exp_eq hz).trans (h _ hz)}

private theorem eventually_log :
    ∀ᶠ x : ℝ in atTop, ∀ᶠ z in 𝓝 (x : ℂ), f z = Complex.log (L z) := by
  let s := Ioo (-Real.pi) Real.pi
  have h : Tendsto (fun x : ℝ => (f x).im) atTop (𝓝 0) :=
    Complex.continuous_im.continuousAt.tendsto.comp hf.tendsto
  filter_upwards [eventually_gt_atTop (1/2), h.eventually
    (show ∀ᶠ y in 𝓝 (0:ℝ), y ∈ s from
      Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with x hx hx'
  have hx'' : 0 < (x : ℂ).re := lt_trans (by norm_num) hx
  filter_upwards [Complex.continuous_re.continuousAt (lt_mem_nhds hx),
    (Complex.continuous_im.continuousAt.comp
      (hf.analytic _ hx'').continuousAt) (isOpen_Ioo.mem_nhds hx')] with z hz hz'
  rw [← hf.exp_eq hz, Complex.log_exp hz'.1 hz'.2.le]

theorem unique (hg : IsLog L g) : EqOn f g {z | 0 < z.re} := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hf.eventually_log.and hg.eventually_log)).exists
  exact hf.analytic.eqOn_of_preconnected_of_eventuallyEq hg.analytic
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (z₀ := x) hx (by filter_upwards [hx₁,hx₂] with z h₁ h₂ using h₁.trans h₂.symm)

theorem exp_pos_of_pos (h : ∀ x : ℝ, 1/2 < x → 0 < L x)
    {x : ℝ} (hx : 0 < x) : 0 < Complex.exp (f x) := by
  apply exp_pos_of_real ∘ Complex.conj_eq_iff_im.mpr
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => (f t).im) (Ioi 0) := fun t ht =>
    Complex.imCLM.analyticAt _ |>.comp
      ((hf.analytic (t : ℂ) ht).restrictScalars.comp (Complex.ofRealCLM.analyticAt t))
  obtain ⟨y,hy,hy'⟩ := ((eventually_gt_atTop (1/2)).and hf.eventually_log).exists
  refine ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    analyticOnNhd_const isPreconnected_Ioi (z₀ := y) (lt_trans (by norm_num) hy) ?_ hx
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hy', lt_mem_nhds hy]
    with t ht ht'
  rw [ht, Complex.log_im]
  obtain ⟨h₁,h₂⟩ := Complex.nonneg_iff.mp (h _ ht').le
  exact Complex.arg_eq_zero_iff.mpr ⟨h₁,h₂.symm⟩

omit hf in
theorem exp_pos {ι : Type*} [Base ι] {E : Euler ι}
    (h : IsLog E.L f) (hE : E.Good (-1/2)) (hr : E.IsReal)
    {x : ℝ} (hx : 0 < x) : 0 < Complex.exp (f x) :=
  h.exp_pos_of_pos (fun _ hy => hE.L_pos hr (by linarith)) hx

theorem exists_extension : ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F {z | 0 < z.re} ∧
    (∀ z : ℂ, 0 < z.re → F z ≠ 0) ∧
    (∀ z : ℂ, 1/2 < z.re → F z = L z) :=
  ⟨_,hf.analytic.cexp, fun _ _ => Complex.exp_ne_zero _, fun _ => hf.exp_eq⟩

end IsLog

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
