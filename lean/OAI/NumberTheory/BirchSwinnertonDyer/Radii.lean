module
public import OAI.NumberTheory.BirchSwinnertonDyer.Positive
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! # Taylor radii at zero; next coefficient -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Taylor.Page
open Complex Filter Topology Set Metric

theorem tc_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    tc f = tc g := by
  funext n
  rw [tc,tc,h.iteratedDeriv_eq n]

private theorem radius_eq {u f g : ℂ → ℂ} {R : ℝ} (hu : Differentiable ℂ u) (hR : 0 < R)
    (hz : ∃ z : ℂ, ‖z‖ = R ∧ u z = 0)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (he : f =ᶠ[𝓝 0] g)
    (J : ℂ → ℂ) (hJ : Differentiable ℂ J)
    (h : ∀ᶠ z in 𝓝 0, J (f z) * u z = 1) :
    radius f = ENNReal.ofReal R := by
  rw [radius, tc_congr he]
  let p := FormalMultilinearSeries.ofScalars ℂ (tc g)
  have hp : HasFPowerSeriesAt g p 0 :=
    (hg.analyticAt (ball_mem_nhds _ hR)).hasFPowerSeriesAt
  change p.radius = _
  apply le_antisymm
  · by_contra! hr
    obtain ⟨z,hz,huz⟩ := hz
    have hpr : 0 < p.radius := (ENNReal.ofReal_pos.mpr hR).trans hr
    have hm : z ∈ eball (0:ℂ) p.radius := by simpa [edist_dist,hz] using hr
    have hv : J (p.sum z) * u z = 1 := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (f:=fun z => J (p.sum z) * u z)
        (fun z hz => ((hJ.analyticAt _).comp (p.analyticOnNhd z hz)).fun_mul (hu.analyticAt z))
        analyticOnNhd_const
        (isConnected_eball hpr).isPreconnected (mem_eball_self hpr) ?_ hm
      obtain ⟨r,hp⟩ := hp
      filter_upwards [h,he,eball_mem_nhds (0:ℂ) hp.r_pos] with z hv he hz
      have he' : p.sum z = f z := by simpa only [he, zero_add, FormalMultilinearSeries.sum] using (hp.hasSum hz).tsum_eq
      rwa [he']
    simp [huz] at hv
  · by_contra! hr
    obtain ⟨r,hr0,hrp,hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    let r' := r.toNNReal
    have hr' : 0 < r' := ENNReal.coe_pos.mp ((show 0 ≤ p.radius from bot_le).trans_lt hrp)
    have hs := (hg.mono (closedBall_subset_ball (show (r':ℝ) < R from
      by simpa [r',hr0] using ENNReal.ofReal_lt_ofReal_iff hR |>.mp hrR))).hasFPowerSeriesOnBall hr'
    exact hrp.not_ge ((hp.eq_formalMultilinearSeries hs.hasFPowerSeriesAt).symm ▸ hs.r_le)

private theorem radii {u : ℂ → ℂ} {R : ℝ} (hu : Differentiable ℂ u) (hR : 0 < R)
    (hz : ∃ z : ℂ, ‖z‖ = R ∧ u z = 0) (hn : ∀ z ∈ ball 0 R, u z ≠ 0)
    (hs : u 0 ∈ slitPlane) :
    radius (fun z => (u z)⁻¹) = ENNReal.ofReal R ∧
      radius (fun z => log (u z)) = ENNReal.ofReal R := by
  have hm := ball_mem_nhds (0:ℂ) hR
  constructor
  · exact radius_eq hu hR hz (hu.differentiableOn.inv hn) EventuallyEq.rfl id
      differentiable_id ((eventually_mem_set.mpr hm).mono fun z hz => inv_mul_cancel₀ (hn z hz))
  obtain ⟨g,h0,hg⟩ := ((hu.differentiableOn.deriv isOpen_ball).div
    hu.differentiableOn hn).isExactOn_ball.with_val_at 0 (log (u 0))
  refine radius_eq hu hR hz
    (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt) ?_
    (fun z => exp (-z)) (by fun_prop) ?_
  · obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hm
      (hu.continuous.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hs)))
    have hd z (hz : z ∈ ball 0 r) : HasDerivAt (fun z => log (u z) - g z) 0 z := by
      simpa using! ((hu z).hasDerivAt.clog (hb hz).2).sub (hg z (hb hz).1)
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    have hh := isOpen_ball.is_const_of_deriv_eq_zero ((convex_ball _ _).isPreconnected)
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hz (mem_ball_self hr)
    simpa [h0,sub_eq_zero] using hh
  · filter_upwards [hm] with z hz
    rw [exp_neg, exp_log (hn z hz), inv_mul_cancel₀ (hn z hz)]

theorem differentiable_u {p : Page} (ha : p.A ≠ 0) (hh : Differentiable ℂ p.H) :
    Differentiable ℂ p.u :=
  ((differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr ha))).mul
    (differentiable_one_div_Gamma.comp (differentiable_id.const_add 1))).mul hh

end BSDSpec.Taylor.Page

namespace BSD.Common.EC
open Complex Filter Topology Set Metric
open BSDSpec.Taylor Page

variable (E : EC ℚ)

theorem page_differentiable_u : Differentiable ℂ E.page.u :=
  differentiable_u E.page_A_pos.ne' fun z => (E.page_H_entire z).differentiableAt

variable [HalfPlane]

theorem page_H_ball {z : ℂ} (hz : ‖z‖ < E.page.first) : E.page.H z ≠ 0 := by
  intro h
  have he := E.page_line (z:=z) (by rw [Page.G,h,mul_zero])
  have hn : z ≠ 0 := by rintro rfl; exact E.page_H_ne h
  let x := I*(z.im:ℂ)
  have hx : x = z := by apply Complex.ext <;> simp [x,he]
  have him : z.im ≠ 0 := fun h => hn (Complex.ext he h)
  let t : Half := ⟨|z.im|,abs_pos.mpr him⟩
  have ht : E.page.m t ≠ 0 := by
    apply (E.page_m_H t).mpr
    change E.page.H (I*↑|z.im|) = 0
    rcases abs_choice z.im with hp|hp
    · rw [hp]; exact (congrArg E.page.H hx).trans h
    rw [hp, ofReal_neg,mul_neg,page_even]; exact (congrArg E.page.H hx).trans h
  exact hz.not_ge ((E.page_first.2 (show (t:ℝ) ∈ E.page.heights from
    ⟨t.property,ht⟩)).trans (abs_im_le_norm z))

theorem page_u_slit : E.page.u 0 ∈ slitPlane := by
  rw [page_u_zero, page_B_lead]
  exact Or.inl E.page_B_pos

theorem page_radii :
    radius (fun z => (E.page.u z)⁻¹) = ENNReal.ofReal (min 1 E.page.first) ∧
      radius (fun z => log (E.page.u z)) = ENNReal.ofReal (min 1 E.page.first) := by
  refine radii E.page_differentiable_u (lt_min one_pos E.page_first_pos) ?_ ?_ E.page_u_slit
  · rcases min_choice (1:ℝ) E.page.first with h|h
    · exact ⟨-1,by simp [h],by simp [Page.u]⟩
    · have hz := (E.page_m_H ⟨_,E.page_first_pos⟩).mp E.page_first.1.2
      refine ⟨_,?_, by rw [Page.u,hz,mul_zero]⟩
      simp [h, E.page_first_pos.le]
  · intro z hz
    rw [mem_ball_zero_iff, lt_min_iff] at hz
    have hg : 0 < (1 + z).re := by
      rw [add_re,one_re]
      linarith [(abs_le.mp (abs_re_le_norm z)).1]
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr
      (.inl (ofReal_ne_zero.mpr E.page_A_pos.ne'))) (inv_ne_zero (Gamma_ne_zero_of_re_pos hg)))
      (E.page_H_ball hz.2)

omit [HalfPlane] in
private theorem tc_one_shift (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    tc (fun z => z^n * f z) (n+1) = deriv f 0 := by
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    simp_rw [pow_succ',mul_assoc]
    exact (tc_shift ((analyticAt_id.fun_pow _).fun_mul hf) _).trans ih

theorem page_next :
    iteratedDeriv (E.page.r+1) E.page.L 1 / (E.page.r+1).factorial =
      (Real.eulerMascheroniConstant - Real.log E.page.A) * E.page.B := by
  have h := congrFun (iteratedDeriv_comp_const_add (E.page.r+1) E.page.L 1) 0
  simp only [add_zero] at h
  rw [←h, ←tc]
  simp only [Page.L,add_sub_cancel_left]
  rw [tc_one_shift _ (E.page_differentiable_u.analyticAt _)]
  have hd := (E.page_H_entire 0).differentiableAt.hasDerivAt
  have hz : deriv E.page.H 0 = 0 := by
    have h := iteratedDeriv_comp_neg 1 E.page.H 0
    rw [funext E.page_even] at h
    simp at h
    linear_combination h /2
  rw [hz] at hd
  have hΓ : HasDerivAt Gamma (-Real.eulerMascheroniConstant) (1+0) := by
    simpa using hasDerivAt_Gamma_one
  have hA := (hasDerivAt_id' (0:ℂ)).neg.const_cpow
    (Or.inl (ofReal_ne_zero.mpr E.page_A_pos.ne'))
  have hG := (hΓ.comp (0:ℂ) ((hasDerivAt_id' _).const_add 1)).inv (by simp)
  refine ((hA.mul hG).mul hd).deriv.trans ?_
  simp [page_H_zero, page_B_lead,ofReal_log E.page_A_pos.le]
  left; ring

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
