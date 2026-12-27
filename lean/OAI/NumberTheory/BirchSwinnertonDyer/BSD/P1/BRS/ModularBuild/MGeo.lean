module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base

/-!
# Straightening coordinates

Geometric and analytic facts for BRS.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace ModularBuild

open Complex Set Filter
open scoped Real Topology ComplexConjugate

variable {z : ℂ}

def w (z : ℂ) := (1+z)/(1-z)

lemma sub_ne (h : z.im ≠ 0) : 1-z ≠ 0 :=
  sub_ne_zero.mpr fun e => h (by rw [← e, one_im])

lemma add_ne (hz : 0 < z.im) : 1+z ≠ 0 := upper_ne (by simpa)

lemma sub_sq_ne (hz : 0 < z.im) : 1 - z^2 ≠ 0 := by
  convert mul_ne_zero (sub_ne hz.ne') (add_ne hz) using 1
  ring

lemma tau_split (hz : 0 < z.im) : tau z = w z + w (-z) := by
  have := add_ne hz
  have := sub_ne hz.ne'
  have := sub_sq_ne hz
  unfold tau w
  rw [sub_neg_eq_add]
  field_simp
  ring

lemma tau_S (hz : 0 < z.im) : tau (S z) = -tau z := by
  unfold tau
  rw [← neg_div, div_eq_div_iff (sub_sq_ne (im_S_pos hz)) (sub_sq_ne hz)]
  have := upper_ne hz
  unfold S
  field_simp; ring

lemma analytic_tau (hz : 0 < z.im) : AnalyticAt ℂ tau z := by
  unfold tau
  have := sub_sq_ne hz
  fun_prop

lemma w_re (z : ℂ) : (w z).re = (1 - ‖z‖^2) / ‖1-z‖^2 := by
  simp [w, div_re, Complex.sq_norm, normSq_apply, ← add_div]
  ring

lemma w_add (h : z.im ≠ 0) : w z + 1 = 2/(1-z) := by
  have := sub_ne h
  unfold w; field_simp; ring

lemma w_add_re (h : z.im ≠ 0) :
    (w z).re + 1 = 2*(1-z.re) / ‖1-z‖^2 := by
  simpa [div_re, normSq_eq_norm_sq] using congrArg re (w_add h)

private lemma tau_re (hz : 0 < z.im) :
    ∃ c : ℝ, 0 < c ∧ (tau z).re = (1-‖z‖) * c := by
  rw [tau_split hz, add_re, w_re, w_re, norm_neg, sub_neg_eq_add]
  have := sub_ne hz.ne'
  have := add_ne hz
  exact ⟨(1+‖z‖)*(1/‖1-z‖^2 + 1/‖1+z‖^2), by positivity, by ring⟩

lemma tau_zero (hz : 0 < z.im) : (tau z).re = 0 ↔ ‖z‖ = 1 := by
  obtain ⟨c, hc, e⟩ := tau_re hz
  rw [e, mul_eq_zero, or_iff_left hc.ne', sub_eq_zero, eq_comm]

lemma tau_neg (hz : 0 < z.im) : (tau z).re < 0 ↔ 1 < ‖z‖ := by
  obtain ⟨c, hc, e⟩ := tau_re hz
  rw [e, ← zero_mul c, mul_lt_mul_iff_left₀ hc, sub_neg]

lemma tau_nonpos (hz : 0 < z.im) : (tau z).re ≤ 0 ↔ 1 ≤ ‖z‖ := by
  obtain ⟨c, hc, e⟩ := tau_re hz
  rw [e, ← zero_mul c, mul_le_mul_iff_left₀ hc, sub_nonpos]

private lemma w_nonpos (h : 1 ≤ ‖z‖) : (w z).re ≤ 0 := by
  rw [w_re]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

lemma w_bounds (hz : Region z) : (w z).re ∈ Icc (-1) 0 := by
  have : 0 ≤ (w z).re + 1 := by
    rw [w_add_re hz.im.ne']
    have := sub_nonneg.mpr (abs_le.mp hz.re).2
    positivity
  exact ⟨by linarith, w_nonpos hz.one⟩

private lemma re_lt (h : z.im ≠ 0) (hw : -1 < (w z).re) : z.re < 1 := by
  have hn : 0 < ‖1-z‖ ^ 2 := by have := sub_ne h; positivity
  have h' := (div_pos_iff_of_pos_right hn).mp
    (show 0 < 2*(1-z.re) / ‖1-z‖^2 by rw [← w_add_re h]; linarith)
  linarith

lemma interior (hz : 0 < z.im) (ht : tau z ∈ band) :
    Region z ∧ |z.re| < 1 := by
  obtain ⟨h, h'⟩ := ht
  replace h' := (tau_nonpos hz).mp h'
  rw [tau_split hz, add_re] at h
  have hr : |z.re| < 1 := by
    have hn := re_lt (z := -z) (by simp [hz.ne']) (by linarith [w_nonpos h'])
    rw [neg_re] at hn
    exact abs_lt.mpr ⟨by linarith,
      re_lt hz.ne' (by linarith [w_nonpos (z := -z) (by simpa)])⟩
  exact ⟨⟨hz, hr.le, h'⟩, hr⟩

lemma tau_inj {x : ℂ} (hx : 0 < x.im) (hz : 0 < z.im) (e : tau x = tau z) : x = z := by
  unfold tau at e
  rw [div_eq_div_iff (sub_sq_ne hx) (sub_sq_ne hz)] at e
  have : x^2 = z^2 := by linear_combination e / 4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
  · exact h
  rw [h, neg_im] at hx; linarith

variable {t : ℂ}

lemma u_sq (t : ℂ) : u t ^ 2 = -((2-t)/(2+t)) := by
  rw [u, mul_pow, I_sq, ← cpow_mul_nat]
  norm_num

private lemma den_ne (ht : t ∈ band) : 2+t ≠ 0 :=
  ne_of_apply_ne re (by simp; linarith [ht.1])

private lemma slit (ht : t ∈ band) : (2-t)/(2+t) ∈ slitPlane := by
  have hn := normSq_pos.mpr (den_ne ht)
  obtain ⟨h, h'⟩ := ht
  by_cases hi : t.im = 0
  · left
    simp [div_re, hi]
    exact div_pos (mul_pos (by linarith) (by linarith)) hn
  · right
    simp only [div_im, sub_im, sub_re, add_im, add_re, re_ofNat, im_ofNat, ← sub_div]
    exact div_ne_zero (by intro e; apply hi; linear_combination -e / 4) hn.ne'

lemma u_analytic (ht : t ∈ band) : AnalyticAt ℂ u t :=
  analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.add analyticAt_id) (den_ne ht)).cpow analyticAt_const (slit ht))

lemma u_im (ht : t ∈ band) : 0 < (u t).im := by
  rw [u, I_mul_im, cpow_def_of_ne_zero (slitPlane_ne_zero (slit ht)), exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  generalize hv : (2-t)/(2+t) = v
  have h : v.arg < π :=
    arg_lt_pi_iff.mpr (Or.imp_left (fun h => h.le) (show v ∈ slitPlane from hv ▸ slit ht))
  simp [log_im]
  constructor <;> linarith [neg_pi_lt_arg v]

lemma tau_u (ht : t ∈ band) : tau (u t) = t := by
  have := den_ne ht
  rw [tau, div_eq_iff (sub_sq_ne (u_im ht)), u_sq]
  field_simp; ring

lemma u_tau (hz : 0 < z.im) (ht : tau z ∈ band) : u (tau z) = z :=
  tau_inj (u_im ht) hz (tau_u ht)

lemma u_region (ht : t ∈ band) : Region (u t) :=
  (interior (u_im ht) (by rwa [tau_u ht])).1

private lemma u_deriv (ht : t ∈ band) :
    u t * deriv u t = 2 / (2+t)^2 := by
  have h := ((u_analytic ht).differentiableAt.hasDerivAt.pow 2).deriv
  have h' := (((hasDerivAt_id' t).const_sub 2).div
    ((hasDerivAt_id' t).const_add 2) (den_ne ht)).neg.deriv
  rw [show u ^ 2 = -((fun x => 2 - x) / fun x => 2 + x) from funext u_sq, h'] at h
  norm_num at h
  linear_combination -h / 2

lemma deriv_u_ne (ht : t ∈ band) : deriv u t ≠ 0 := by
  have h : u t * deriv u t ≠ 0 :=
    u_deriv ht ▸ div_ne_zero two_ne_zero (pow_ne_zero _ (den_ne ht))
  exact right_ne_zero_of_mul h

lemma deriv_u_bound (ht : t ∈ band) :
    (1+|t.im|)^2 * ‖deriv u t‖ ≤ 8 := by
  have hi := abs_im_le_norm (2+t)
  have hr := re_le_norm (2+t)
  simp only [add_im, add_re, im_ofNat, re_ofNat, zero_add] at hi hr
  have hu : 1 + |t.im| ≤ 2 * ‖2+t‖ := by linarith [ht.1]
  calc
    _ ≤ (2 * ‖2+t‖)^2 * ‖u t * deriv u t‖ := by
      rw [norm_mul]
      gcongr
      exact le_mul_of_one_le_left (norm_nonneg _) (u_region ht).one
    _ = _ := by
      rw [u_deriv ht, norm_div, Complex.norm_two, norm_pow]
      have := norm_pos_iff.mpr (den_ne ht)
      field_simp
      norm_num

/-- Orientation and parametrization of the arc integral. -/
lemma u_arc (y : ℝ) :
    u (I * y) = (y + 2*I) / ofReal (√(y^2+4)) := by
  have ht : I * y ∈ band := by norm_num [band]
  refine tau_inj (u_im ht) ?_ ?_
  · simp [div_ofReal_im]; positivity
  rw [tau_u ht]
  symm
  rw [tau, div_eq_iff (sub_sq_ne (by simp [div_ofReal_im]; positivity)),
    div_pow, ← ofReal_pow, Real.sq_sqrt (by positivity)]
  have hn : ofReal (y^2+4) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp
  push_cast
  linear_combination (8 + 4*(y:ℂ)^2 + 4*I*y) * I_sq

/-! Compactification geometry: the two points ±1 and infinity. -/

variable {ι : Type} {F : Ultrafilter ι} {x : ι → ℂ}

lemma ultralimit {α : Type} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {y : ι → α} (h : ∀ᶠ i in F, y i ∈ s) : ∃ a ∈ s, Tendsto y F (𝓝 a) :=
  hs.ultrafilter_le_nhds' (F.map y) h

lemma limit_region (hx : ∀ᶠ i in F, Region (x i)) :
    (∃ z, Region z ∧ Tendsto x F (𝓝 z)) ∨
    Tendsto (fun i => (x i).im) F atTop ∨ Tendsto x F (𝓝 1) ∨ Tendsto x F (𝓝 (-1)) := by
  by_cases h : Tendsto (fun i => (x i).im) F atTop
  · exact Or.inr (Or.inl h)
  rw [tendsto_atTop] at h
  obtain ⟨b, hb⟩ := not_forall.mp h
  have h' : ∀ᶠ i in F, ¬ b ≤ (x i).im :=
    Ultrafilter.compl_mem_iff_notMem.mpr hb
  have hr : ∀ᶠ i in F, x i ∈ (Icc (-1) 1 ×ℂ Icc 0 b) := by
    filter_upwards [hx, h'] with i hi hi'
    exact ⟨abs_le.mp hi.re, hi.im.le, le_of_not_ge hi'⟩
  obtain ⟨z, ⟨hre, hi⟩, hz⟩ := ultralimit (isCompact_Icc.reProdIm isCompact_Icc) hr
  have hn : 1 ≤ ‖z‖ := ge_of_tendsto hz.norm (hx.mono fun _ h => h.one)
  rcases hi.1.lt_or_eq with him|him
  · exact .inl ⟨z, ⟨him, abs_le.mpr hre, hn⟩, hz⟩
  right; right
  have e : z = ofReal z.re := Complex.ext rfl him.symm
  rw [e, norm_real, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).mp (le_antisymm (abs_le.mpr hre) hn) with he|he
  · exact .inl ((show z = 1 from e.trans (by simp [he])) ▸ hz)
  · exact .inr ((show z = -1 from e.trans (by simp [he])) ▸ hz)

def X (z : ℂ) := (tau z).re
def Y (z : ℂ) := |(tau z).im|
lemma Y_nonneg (z : ℂ) : 0 ≤ Y z := abs_nonneg _

def W (z : ℂ) := S (z-1)

lemma W_im (hz : 0 < z.im) : 0 < (W z).im := im_S_pos (by simpa)

lemma W_eq (hz : 0 < z.im) : W z * 2 = w z + 1 := by
  rw [w_add hz.ne', W, S, ← neg_sub 1 z, inv_neg]
  ring

lemma W_re (hz : Region z) : |(W z).re| ≤ 1 := by
  have h := congrArg re (W_eq hz.im)
  obtain ⟨hr, hr'⟩ := w_bounds hz
  simp at h
  rw [abs_le]
  constructor <;> linarith

lemma limit_one (hx : ∀ᶠ i in F, Region (x i)) (h : Tendsto x F (𝓝 1)) :
    Tendsto (fun i => (W (x i)).im) F atTop ∧
    Tendsto (fun i => Y (x i)) F atTop ∧
    ∃ a ∈ Icc (-1) 0, Tendsto (fun i => X (x i)) F (𝓝 a) ∧
      Tendsto (fun i => W (x i) * 2 - Y (x i) * I) F (𝓝 (a+1)) := by
  have hn : Tendsto (fun i => ‖W (x i)‖) F atTop := by
    simp only [W, norm_S]
    apply Tendsto.inv_tendsto_nhdsGT_zero
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hx.mono fun i hi => norm_pos_iff.mpr (upper_ne (by simpa using hi.im))⟩
    simpa using (h.sub_const 1).norm
  have hi : Tendsto (fun i => (W (x i)).im) F atTop := by
    refine tendsto_atTop_mono' _ ?_ (hn.atTop_add (tendsto_const_nhds (x := -1)))
    filter_upwards [hx] with i hxi
    have := norm_le_abs_re_add_abs_im (W (x i))
    rw [abs_of_pos (W_im hxi.im)] at this
    linarith [W_re hxi]
  have hw : Tendsto (fun i => w (-x i)) F (𝓝 0) := by
    convert! (h.neg.const_add 1).div (h.neg.const_sub 1) (by norm_num) using 2
    norm_num
  have ht : Tendsto (fun i => (tau (x i)).im) F atTop := by
    refine ((hi.atTop_mul_const zero_lt_two).atTop_add
      (continuous_im.continuousAt.tendsto.comp hw)).congr' ?_
    filter_upwards [hx] with i hxi
    have e := congrArg im (W_eq hxi.im)
    simp at e
    rw [tau_split hxi.im, add_im, e]; rfl
  obtain ⟨a, ha, hl⟩ := ultralimit isCompact_Icc (hx.mono fun _ h => w_bounds h)
  have hX : Tendsto (fun i => X (x i)) F (𝓝 a) := by
    have l := hl.add (continuous_re.continuousAt.tendsto.comp hw)
    rw [zero_re, add_zero] at l
    apply l.congr'
    filter_upwards [hx] with i hxi
    rw [X, tau_split hxi.im, add_re]; rfl
  refine ⟨hi, tendsto_atTop_mono (fun _ => le_abs_self _) ht, a, ha, hX, ?_⟩
  have l := ((continuous_ofReal.continuousAt.tendsto.comp hX).add_const 1).sub hw
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [hx, ht.eventually (eventually_ge_atTop 0)] with i hxi hti
  simp only [Y, X, abs_of_nonneg hti, W_eq hxi.im, Function.comp_apply]
  linear_combination re_add_im (tau (x i)) + tau_split hxi.im

lemma limit_high (h : Tendsto (fun i => (x i).im) F atTop) :
    Tendsto (fun i => tau (x i)) F (𝓝 (-2)) := by
  have h0 : Tendsto (fun i => S (x i)) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_S]
    exact (tendsto_atTop_mono (fun _ => im_le_norm _) h).inv_tendsto_atTop
  have hc : ContinuousAt tau 0 := by unfold tau; fun_prop (disch := simp)
  have l := (hc.tendsto.comp h0).neg
  rw [show tau 0 = 2 by norm_num [tau]] at l
  apply l.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply, tau_S hi, neg_neg]

end ModularBuild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
