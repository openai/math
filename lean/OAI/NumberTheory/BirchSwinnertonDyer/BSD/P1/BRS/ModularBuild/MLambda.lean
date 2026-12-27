module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.MTheta

/-!
# Modular lambda

The theta quartic identity, modular transformations, cusp normalization
and derivative formula for BRS.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace ModularBuild

open Complex Set Filter Function.Periodic
open scoped Real Topology ComplexConjugate

variable {z : ℂ}

lemma q_inv {w : ℂ} (hw : ‖w‖ < 1) (hw' : w ≠ 0) :
    ∃ z : ℂ, 0 < z.im ∧ q z = w := by
  refine ⟨invQParam 2 w, ?_, qParam_two ▸ qParam_right_inv two_ne_zero hw'⟩
  rw [im_invQParam]
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    (Real.log_neg (norm_pos_iff.mpr hw') hw)

private structure Cusp (f : ℂ → ℂ) : Prop where
  periodic : Function.Periodic f 2
  analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ f z
  lim : Tendsto f atI (𝓝 0)

namespace Cusp

variable {f : ℂ → ℂ}

private lemma zero (h : Cusp f) : cuspFunction 2 f 0 = 0 :=
  cuspFunction_zero_of_zero_at_inf zero_lt_two h.lim

private lemma comp (h : Cusp f) (z : ℂ) : cuspFunction 2 f (q z) = f z :=
  qParam_two ▸ eq_cuspFunction two_ne_zero (by simpa using h.periodic) z

private lemma disk (h : Cusp f) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (cuspFunction 2 f) z := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have per : Function.Periodic f (ofReal 2) := by simpa using h.periodic
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  by_cases hw' : w = 0
  · rw [hw']
    exact differentiableAt_cuspFunction_zero zero_lt_two per
      (eventually_atI.mono fun _ hz => (h.analytic hz).differentiableAt)
      (ZeroAtFilter.boundedAtFilter h.lim)
  obtain ⟨x, hx, rfl⟩ := q_inv hw hw'
  exact qParam_two ▸ differentiableAt_cuspFunction two_ne_zero per
    (h.analytic hx).differentiableAt

private lemma div_q (h : Cusp f) :
    Tendsto (fun z => f z / q z) atI (𝓝 (deriv (cuspFunction 2 f) 0)) := by
  have h0 := (h.disk (z := 0) (by simp)).differentiableAt.hasDerivAt
  simpa [Function.comp_def, h.zero, h.comp, div_eq_inv_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp h0).comp tendsto_q'

end Cusp

/-! Theta quartic identity by modular invariance. -/

private def E (z : ℂ) := A z - B z - C z

private lemma E_T (z : ℂ) : E (z+1) = -E z := by
  unfold E
  rw [A_T, B_T, C_T]; ring

private lemma cusp_E : Cusp E where
  periodic z := by rw [← one_add_one_eq_two, ← add_assoc, E_T, E_T, neg_neg]
  analytic hz := ((analytic_A hz).sub (analytic_B hz)).sub (analytic_C hz)
  lim := by simpa using! (tendsto_A.sub tendsto_B).sub tendsto_C

lemma quartic (hz : 0 < z.im) : A z - B z = C z := by
  let f (z : ℂ) := E z ^ 3 / (A z * B z * C z)
  have hne {w : ℂ} (hw : 0 < w.im) : A w * B w * C w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (A_ne hw) (B_ne hw)) (C_ne hw)
  suffices f z = 0 by
    simpa [f, E, div_eq_zero_iff, hne hz, sub_eq_zero] using this
  refine constant ?_ ?_ ?_ ?_ hz
  · exact fun w hw => ((cusp_E.analytic hw).pow _).div
      (((analytic_A hw).mul (analytic_B hw)).mul (analytic_C hw)) (hne hw)
  · intro w hw
    simp [f, E_T, A_T, B_T, C_T, pow_succ, mul_comm]
  · intro w hw
    have e : E (S w) = -(w^2) * E w := by
      unfold E
      rw [A_S hw, B_S hw, C_S hw]
      ring
    have := upper_ne hw
    unfold f
    rw [e, A_S hw, B_S hw, C_S hw]
    field_simp
  · have h := ((cusp_E.lim.pow 2).mul cusp_E.div_q).div
      ((tendsto_A.mul tendsto_B).mul tendsto_C_div_q) (by norm_num)
    norm_num at h
    refine h.congr fun w => ?_
    have := q_ne w
    simp only [Pi.div_apply, f]
    field_simp

/-! Modular lambda. -/

lemma mlam_eq (z : ℂ) : mlam z = 1 - B z / A z := rfl

lemma one_sub_mlam (z : ℂ) : 1 - mlam z = B z / A z := by rw [mlam_eq, sub_sub_cancel]

lemma mlam_C (hz : 0 < z.im) : mlam z = C z / A z := by
  rw [mlam_eq, ← quartic hz, sub_div, div_self (A_ne hz)]

lemma mlam_periodic : Function.Periodic mlam 2 := by
  intro z
  rw [← one_add_one_eq_two, ← add_assoc, mlam_eq, mlam_eq, A_T, B_T, B_T, A_T]

lemma analytic_mlam (hz : 0 < z.im) : AnalyticAt ℂ mlam z :=
  analyticAt_const.sub ((analytic_B hz).div (analytic_A hz) (A_ne hz))

lemma mlam_ne (hz : 0 < z.im) : mlam z ≠ 0 :=
  mlam_C hz ▸ div_ne_zero (C_ne hz) (A_ne hz)

lemma one_sub_ne (hz : 0 < z.im) : 1 - mlam z ≠ 0 :=
  one_sub_mlam z ▸ div_ne_zero (B_ne hz) (A_ne hz)

lemma mlam_T (z : ℂ) : mlam (z+1) = 1 - (1 - mlam z)⁻¹ := by
  rw [mlam_eq, one_sub_mlam, A_T, B_T, inv_div]

lemma mlam_S (hz : 0 < z.im) : mlam (S z) = 1 - mlam z := by
  rw [mlam_C (im_S_pos hz), one_sub_mlam, C_S hz, A_S hz]
  have := upper_ne hz
  field_simp

lemma tendsto_mlam : Tendsto mlam atI (𝓝 0) := by
  simpa using! (tendsto_B.div tendsto_A one_ne_zero).const_sub 1

lemma tendsto_mlam_div_q : Tendsto (fun z => mlam z / q z) atI (𝓝 16) := by
  have h := tendsto_C_div_q.div tendsto_A one_ne_zero
  rw [div_one] at h
  refine h.congr' (eventually_atI.mono fun z hz => ?_)
  simp [mlam_C hz, div_right_comm]

private lemma cusp_mlam : Cusp mlam := ⟨mlam_periodic, analytic_mlam, tendsto_mlam⟩

def disk := cuspFunction 2 mlam

lemma disk_zero : disk 0 = 0 := cusp_mlam.zero

lemma disk_q (z : ℂ) : disk (q z) = mlam z := cusp_mlam.comp z

lemma analytic_disk (hz : ‖z‖ < 1) : AnalyticAt ℂ disk z := cusp_mlam.disk hz

lemma deriv_disk_zero : deriv disk 0 = 16 := by
  have : atI.NeBot := by
    refine comap_neBot fun s hs => ?_
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    exact ⟨⟨0, x⟩, hx⟩
  exact tendsto_nhds_unique cusp_mlam.div_q tendsto_mlam_div_q

lemma deriv_disk_q (hz : 0 < z.im) :
    deriv mlam z = deriv disk (q z) * (q z * (π * I)) := by
  have h : HasDerivAt q (q z * (π * I)) z := by
    simpa using! ((hasDerivAt_id' z).const_mul (π * I)).cexp
  simpa only [Function.comp_def, disk_q] using
    ((analytic_disk (q_lt hz)).differentiableAt.hasDerivAt.comp z h).deriv

private lemma deriv_T (hz : 0 < z.im) :
    deriv mlam (z+1) = -(deriv mlam z / (1 - mlam z)^2) := by
  have h := ((((analytic_mlam hz).differentiableAt.hasDerivAt.const_sub 1).inv
    (one_sub_ne hz)).const_sub 1).deriv
  simpa [← mlam_T, deriv_comp_add_const] using h

private lemma deriv_S (hz : 0 < z.im) :
    deriv mlam (S z) = -(z^2) * deriv mlam z := by
  have h1 : HasDerivAt S (1 / z^2) z := by
    simpa [neg_div] using! ((hasDerivAt_id' z).inv (upper_ne hz)).neg
  have h2 := (analytic_mlam (im_S_pos hz)).differentiableAt.hasDerivAt.comp z h1
  have h3 := (analytic_mlam hz).differentiableAt.hasDerivAt.const_sub 1
  have := h2.unique (h3.congr_of_eventuallyEq
    ((eventually_upper hz).mono fun _ h => mlam_S h))
  have h := upper_ne hz
  field_simp at this
  linear_combination this

lemma deriv_mlam (hz : 0 < z.im) :
    deriv mlam z = π * I * (A z * mlam z * (1 - mlam z)) := by
  let g (w : ℂ) := A w * mlam w * (1 - mlam w)
  let f (w : ℂ) := deriv mlam w / g w
  have g0 {w : ℂ} (hw : 0 < w.im) : g w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (A_ne hw) (mlam_ne hw)) (one_sub_ne hw)
  suffices f z = π * I from (div_eq_iff (g0 hz)).mp this
  refine constant ?_ ?_ ?_ ?_ hz
  · exact fun w hw => (analytic_mlam hw).deriv.div
      (((analytic_A hw).mul (analytic_mlam hw)).mul
        (analyticAt_const.sub (analytic_mlam hw))) (g0 hw)
  · intro w hw
    unfold f
    rw [div_eq_div_iff (g0 (up_t hw)) (g0 hw)]
    have e := (eq_div_iff (A_ne hw)).mp (one_sub_mlam w)
    have := one_sub_ne hw
    unfold g
    rw [deriv_T hw, A_T, mlam_T, ← e]
    field_simp
    ring
  · intro w hw
    unfold f
    rw [div_eq_div_iff (g0 (im_S_pos hw)) (g0 hw)]
    unfold g
    rw [deriv_S hw, A_S hw, mlam_S hw]
    ring
  · have h := (analytic_disk (z := 0) (by simp)).deriv.continuousAt.tendsto.comp tendsto_q
    rw [deriv_disk_zero] at h
    have lim := (h.mul_const (π*I)).div
      ((tendsto_A.mul tendsto_mlam_div_q).mul (tendsto_mlam.const_sub 1)) (by norm_num)
    rw [show 16 * ((π:ℂ)*I) / (1*16*(1-0)) = π*I by ring] at lim
    refine lim.congr' <| eventually_atI.mono fun w hw => ?_
    have := q_ne w
    simp only [Pi.div_apply, Function.comp_apply, f, g, deriv_disk_q hw]
    field_simp

lemma piI_ne : π * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero

lemma deriv_mlam_ne (hz : 0 < z.im) : deriv mlam z ≠ 0 :=
  deriv_mlam hz ▸ mul_ne_zero piI_ne (mul_ne_zero
    (mul_ne_zero (A_ne hz) (mlam_ne hz)) (one_sub_ne hz))

lemma deriv_disk_ne (hz : ‖z‖ < 1) : deriv disk z ≠ 0 := by
  by_cases h : z = 0
  · rw [h, deriv_disk_zero]; norm_num
  obtain ⟨x, hx, rfl⟩ := q_inv hz h
  intro e
  exact deriv_mlam_ne hx (by rw [deriv_disk_q hx, e, zero_mul])

lemma j_periodic : Function.Periodic j 2 := fun z => by rw [j, mlam_periodic, ← j]

lemma j_S (hz : 0 < z.im) : j (S z) = j z := by
  rw [j, mlam_S hz, j]; ring

lemma analytic_j (hz : 0 < z.im) : AnalyticAt ℂ j z :=
  ((analytic_mlam hz).mul (analyticAt_const.sub (analytic_mlam hz))).div
    analyticAt_const (by norm_num)

lemma j_ne (hz : 0 < z.im) : j z ≠ 0 :=
  div_ne_zero (mul_ne_zero (mlam_ne hz) (one_sub_ne hz)) (by norm_num)

lemma hasDerivAt_j (hz : 0 < z.im) :
    HasDerivAt j (π * I * A z * (1 - 2 * mlam z) * j z) z := by
  have h := (analytic_mlam hz).differentiableAt.hasDerivAt
  convert! (h.mul (h.const_sub 1)).div_const 16 using 1
  rw [j, deriv_mlam hz]
  ring

lemma tendsto_j : Tendsto j atI (𝓝 0) := by
  simpa using! (tendsto_mlam.mul (tendsto_mlam.const_sub 1)).div_const 16

lemma base_periodic : Function.Periodic base 2 :=
  fun z => by rw [base, mlam_periodic, theta_periodic, ← base]

lemma base_S (hz : 0 < z.im) : phi 1 z * base (S z) = -base z := by
  rw [base, ← mul_assoc, phi_theta_S, mlam_S hz, base]; ring

lemma analytic_base (hz : 0 < z.im) : AnalyticAt ℂ base z :=
  (analytic_theta hz).mul (analyticAt_const.sub (analyticAt_const.mul (analytic_mlam hz)))

lemma tendsto_base : Tendsto base atI (𝓝 1) := by
  simpa using! tendsto_theta.mul ((tendsto_mlam.const_mul 2).const_sub 1)

lemma theta_conj (z : ℂ) : jacobiTheta (-conj z) = conj (jacobiTheta z) := by
  simp [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_conj]

lemma mlam_conj (z : ℂ) : mlam (-conj z) = conj (mlam z) := by
  unfold mlam
  rw [show -conj z + 1 = -conj (z+1) + 2 by simp; ring, theta_periodic]
  rw [theta_conj, theta_conj]; simp

lemma re_mlam_arc (hz : 0 < z.im) (hn : ‖z‖ = 1) :
    (mlam z).re = 1/2 := by
  have e : -conj z = S z := by simp [S, inv_def, normSq_eq_norm_sq, hn]
  have h := mlam_conj z
  rw [e, mlam_S hz] at h
  have := congrArg re h
  simp only [sub_re, one_re, conj_re] at this
  linarith

end ModularBuild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
