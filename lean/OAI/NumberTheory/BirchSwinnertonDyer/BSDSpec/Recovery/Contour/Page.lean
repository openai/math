module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Line

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
open Complex Filter Set
open scoped Real Topology
open Abelian Sonar BSD.Sonar BSD.Common Taylor

variable [EC.HalfPlane] {A₀ : Points ℚ} {N : ℕ} {E : EC ℚ}

theorem page_echo (hg : gammaDegree A₀ = 1) (h : Completion A₀ N E.page.G)
    {z : ℂ} (hz : 1/2 < z.re) :
    echo N (logDeriv E.page.G) z = logDeriv (fun w => A₀.euler.L (1+w)) z := by
  let a := √N / (2*π)
  have ha : 0 < a := by unfold a; have := h.pos; positivity
  let A (w : ℂ) := exp (Real.log a * w)
  let B (w : ℂ) := Gamma (1+w)
  have e : (fun w => A₀.euler.L (1+w)) =ᶠ[𝓝 z] (fun w => E.page.G w / (A w * B w)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    rw [h.match_L w hw, hg, gammaFactor, pow_one, pow_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'), ← ofReal_log ha.le]
    change _ = A w * B w * _ / _
    have bw : B w ≠ 0 := Gamma_ne_zero_of_re_pos (by change 1/2 < w.re at hw; simp; linarith)
    rw [mul_div_cancel_left₀ _ (mul_ne_zero (show A w ≠ 0 from exp_ne_zero _) bw)]
  have haD : HasDerivAt A (A z * Real.log a) z := by
    simpa [A] using ((hasDerivAt_id' z).const_mul (Real.log a:ℂ)).cexp
  have hp : 0 < (1+z).re := by simp; linarith
  have hbD : HasDerivAt B (deriv Gamma (1+z)) z := by
    have d : DifferentiableAt ℂ Gamma (1+z) := differentiableAt_Gamma _ (fun n he => by
      rw [he] at hp; simp at hp; exact (Nat.cast_nonneg n).not_gt hp)
    simpa [Function.comp_def, B] using d.hasDerivAt.comp z ((hasDerivAt_id' z).const_add (1:ℂ))
  have an : A z ≠ 0 := exp_ne_zero _
  have bn : B z ≠ 0 := Gamma_ne_zero_of_re_pos hp
  have ad : logDeriv A z = Real.log N / 2 - Real.log (2*π) := by
    rw [logDeriv_apply,haD.deriv,mul_div_cancel_left₀ _ an]
    norm_cast
    rw [show a = √N / (2*π) from rfl, Real.log_div (Real.sqrt_pos.2 h.pos).ne'
      (by positivity), Real.log_sqrt h.pos.le]
  have bd : logDeriv B z = logDeriv Gamma (1+z) := by rw [logDeriv_apply,hbD.deriv]; rfl
  have nz : E.page.G z ≠ 0 := fun he => by linarith [E.page_taylor₁.line _ he]
  rw [echo, sonarLogDeriv_congr e, logDeriv_fun_div (g := fun w => A w * B w) z
      nz (mul_ne_zero an bn) (differentiable_page E z)
      (haD.differentiableAt.mul hbD.differentiableAt),
    logDeriv_fun_mul z an bn haD.differentiableAt hbD.differentiableAt, ad, bd, phi]
  ring

theorem page_m_zero (E : EC ℚ) : E.page.m 0 = E.page.r := by
  have hc := E.page_taylor₁.multiplicity 0
  simp only [ofReal_zero, mul_zero] at hc
  have ha := (differentiable_page E).analyticAt 0
  have hr : analyticOrderAt E.page.G 0 = E.page.r :=
    ha.analyticOrderAt_eq_natCast.mpr
      ⟨E.page.H,E.page_H_entire 0,E.page_H_ne,Eventually.of_forall fun _ => by simp [Page.G]⟩
  exact_mod_cast hc.symm.trans hr

theorem page_line (av : A₀.IsAV) (h : Completion A₀ N E.page.G)
    {m : ℂ → ℝ} (hm : Marks A₀.euler m) (v : ℝ) :
    m (I*v) = E.page.m v := by
  obtain ⟨k,hk,mk⟩ := order_line av h hm (z := I*v) (by simp)
  rw [((differentiable_page E).analyticAt _).meromorphicOrderAt_eq,
    E.page_taylor₁.multiplicity] at hk
  have : (E.page.m v : ℤ) = k := WithTop.coe_inj.mp (by simpa using hk)
  simp [mk, ← this]

open scoped ComplexConjugate in
theorem page_sheet (av : A₀.IsAV) (h : Completion A₀ N E.page.G)
    {m : ℂ → ℝ} (hm' : Marks A₀.euler m) (mc : ∀ z, m (conj z) = m z) :
    Sheet (fun v => m (I*v)) (logDeriv E.page.G) := by
  have hm := page_line av h hm'
  have ne (z : ℂ) (hz : 1 ≤ z.re) : E.page.G z ≠ 0 := fun he => by
    linarith [E.page_taylor₁.line _ he]
  refine ⟨fun v => ⟨_,hm v⟩, fun v => ?_, fun {z} hz => ?_, fun {z} hz => ?_⟩
  · simpa using mc (I*v)
  · have ha := (differentiable_page E).analyticAt z
    exact ha.deriv.continuousAt.div ha.continuousAt (ne _ hz.1)
  · have nz : z ≠ 0 := by rintro rfl; norm_num at hz
    simp only [hm, page_m_zero, ofReal_natCast]
    exact E.page_logDeriv_G₁ nz (ne _ hz.1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
