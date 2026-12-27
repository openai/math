module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Local
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# An exponential sum of squared coefficients and its Mellin transform

For Re s > 1, `lamp_mellin` gives the transform in terms of the
Rankin–Selberg series. Given the linear main term and square-root
error in `Radiance`, `Radiance.rank` extends the series multiplied
by s − 1 to Re s > 1/2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

open MeasureTheory

abbrev Wick := Hard s.N × ℕ+
variable (r : ℝ)

/-- Tilt (horizontal shift 2r). -/
def tilt : ℂ := 1 - Complex.I * r

lemma tilt_re : (tilt r).re = 1 := by simp [tilt]

lemma tilt_ne : tilt r ≠ 0 := ne_of_apply_ne Complex.re (by simp [tilt_re])

lemma tilt_zero : tilt 0 = 1 := by simp [tilt]

def glint (i : s.Wick) (t : ℝ) : ℂ :=
  s.L i.2 ^ 2 * cexp (-tilt r * rexp (2 * ht i.1.1 + ht i.2 - t))

def lamp (t : ℝ) : ℂ := ∑' i, s.glint r i t

private lemma glint_cont (i : s.Wick) : Continuous (s.glint r i) := by
  unfold glint; fun_prop

private lemma glint_bound {a : ℝ} (ha : 1 < a) (b : ℝ) :
    ∃ c, Pays c ∧ ∀ q, a ≤ q → q ≤ b → ∀ r i t, Tab (s.glint r i t) (c i + q*t) := by
  obtain ⟨C,hC⟩ := s.growth ((a-1)/4) (by linarith)
  refine ⟨_, (((pays_ht (-2*a) (by linarith)).sub _).prod
    (pays_ht (-(a+1)/2) (by linarith))).const_add (2*C+b^2), fun q hq hb r i t => ?_⟩
  rw [glint,sq]
  refine (((hC _).mul (hC _)).mul (tab_exp _)).mono ?_
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.neg_re,tilt_re]
  nlinarith [ht_nonneg i.2, ht_nonneg i.1.1,
    lose_exp q (by linarith) (2 * ht i.1.1 + ht i.2 - t)]

lemma glint_sum (t : ℝ) : HasSum (fun i => s.glint r i t) (s.lamp r t) :=
  let ⟨_, hc,h⟩ := s.glint_bound (by norm_num : (1:ℝ)<2) 2
  ((hc.const_add (2*t)).summable (fun i => (h _ le_rfl le_rfl r i t).mono (by linarith))).hasSum

lemma lamp_cont : Continuous (s.lamp r) := by
  obtain ⟨_,hc,h⟩ := s.glint_bound (by norm_num : (1:ℝ)<2) 2
  refine continuous_iff_continuousAt.mpr fun t => (hc.const_add (2*t+2)).cont ?_
  filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with x hx i
  exact ⟨(s.glint_cont r i).continuousAt, (h _ le_rfl le_rfl ..).mono (by linarith)⟩

lemma lamp_bound {a : ℝ} (ha : 1 < a) :
    ∃ C, ∀ r t, Tab (s.lamp r t) (C + a*t) :=
  let ⟨_,hc,h⟩ := s.glint_bound ha a
  ⟨_, fun r t => hc.total _ (fun i => (h _ le_rfl le_rfl r i t).mono (by linarith))⟩

open scoped ComplexOrder in
lemma lamp_pos (t : ℝ) : 0 < s.lamp 0 t := by
  apply (s.glint_sum 0 t).summable.tsum_pos _ ((⟨1,by simp⟩,1) : s.Wick)
  · rw [glint,s.one,one_pow,one_mul, tilt_zero,neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact_mod_cast Real.exp_pos _
  · intro i
    rw [glint, tilt_zero,neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact mul_nonneg (s.L_sq_nn _) (by exact_mod_cast Real.exp_nonneg _)

variable {z : ℂ}

private lemma turn (hz : 1 < z.re) {b : ℂ} (hb : 1/2 < b.re) :
    ∫ t : ℝ, cexp (-b * rexp t + z*t) =
      cexp (-z * Complex.log b) * Complex.Gamma z := by
  let S := {b : ℂ | 1/2 < b.re}
  have df : AnalyticOnNhd ℂ (fun b => ∫ t : ℝ, cexp (-b * rexp t + z*t)) S := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro y hy
    refine (integral_diff zero_lt_one ((2*z.re+2)^2) ?_).differentiableWithinAt
    filter_upwards [eventually_re hy] with w hw
    refine ⟨by fun_prop,fun t => ⟨by fun_prop, (tab_exp _).mono ?_⟩⟩
    rw [Complex.add_re, Complex.mul_re,Complex.mul_re,Complex.neg_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero]
    rcases le_total t 0 with h|h
    · rw [abs_of_nonpos h]; nlinarith [Real.exp_pos t]
    · rw [abs_of_nonneg h]
      nlinarith [lose_exp (2*z.re+2) (by linarith) t, Real.exp_pos t]
  have dg : AnalyticOnNhd ℂ (fun b => cexp (-z * Complex.log b) * Complex.Gamma z) S := by
    refine DifferentiableOn.analyticOnNhd (fun x (hx : _ < x.re) => ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have m : x ∈ Complex.slitPlane := Or.inl (show 0 < x.re by linarith)
    exact (((differentiableAt_const _).mul ((Complex.hasDerivAt_log m).differentiableAt)).cexp.mul
      (differentiableAt_const _)).differentiableWithinAt
  apply df.eqOn_of_preconnected_of_frequently_eq dg
    (convex_halfSpace_re_gt _).isPreconnected (show ((1:ℝ):ℂ) ∈ S by norm_num [S]) _ hb
  have nh : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[≠] (↑(1:ℝ))) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => fun e => hx.ne' (Complex.ofReal_injective e))
  apply nh.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : 0 < x := zero_lt_one.trans hx
  rw [← Complex.ofReal_log h.le,
    show Complex.Gamma z = Complex.Gamma (1+(z-1)) by rw [add_sub_cancel],
    ← g_mellin (by simp; linarith),
    ← integral_add_left_eq_self (fun y => g y * cexp ((z-1)*y)) (Real.log x),
    ← integral_const_mul]
  congr 1
  ext1 t
  rw [g,Real.exp_add,Real.exp_log h]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  ring
lemma lamp_mellin (hz : 1 < z.re) :
    ∫ t : ℝ, s.lamp r t * cexp (-z * t) = s.RS z * (cexp (-z * Complex.log (tilt r)) * Complex.Gamma z) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hz
  obtain ⟨c,hc,h⟩ := s.glint_bound ha (2*z.re-a)
  have he := hc.integral (show 0 < z.re-a from by linarith)
    (f := fun i t => s.glint r i t * cexp (-z*t))
    (fun i => (s.glint_cont r i).mul (by fun_prop))
    (fun i t => by
      rcases le_total 0 t with ht|ht
      · exact ((h _ le_rfl (by linarith) r i t).mul (tab_exp _)).mono
          (by simp [abs_of_nonneg ht]; linarith)
      · exact ((h _ (by linarith) le_rfl r i t).mul (tab_exp _)).mono
          (by simp [abs_of_nonpos ht]; linarith))
  simp only [tsum_mul_right] at he
  refine he.unique (((s.RS_sum hz).mul_right _).congr_fun fun i => ?_)
  rw [← integral_neg_eq_self (fun t : ℝ => s.glint r i t * cexp (-z*t))]
  let d := 2 * ht i.1.1 + ht i.2
  rw [← turn hz (by rw [tilt_re]; norm_num),
    ← integral_add_left_eq_self (fun t : ℝ => cexp (-tilt r * rexp t + z*t)) d,
    ← integral_const_mul]
  congr 1
  ext1 t
  rw [glint,sub_neg_eq_add]
  simp only [d,fuse,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring_nf

/-! ## From asymptotics to continuation -/

open scoped ComplexOrder

structure Radiance where
  main : ℝ → ℂ
  pos : 0 < main 0
  bound : ∃ C K, 0 ≤ K ∧ ∀ r t : ℝ, 0 ≤ t →
    Tab (s.lamp r t - main r * rexp t) (C + K * wind r + t/2)

namespace Radiance

variable {s : Setup} (a : s.Radiance)

def sill (t : ℝ) : ℂ := ↑(max 0 (rexp t - 1))

variable (r : ℝ)

def shade (t : ℝ) : ℂ := s.lamp r t - a.main r * sill t

def shield (z : ℂ) : ℂ :=
  a.main r + z * (z-1) * ∫ t : ℝ, a.shade r t * cexp (-z*t)

private lemma shade_cont (z : ℂ) :
    Continuous (fun t : ℝ => a.shade r t * cexp (-z*t)) := by
  unfold shade sill; have := s.lamp_cont r; fun_prop

private lemma shaded {l b : ℝ} (hl : 1/2 < l) (hb : 1 < b) :
    ∃ B K, ∀ r,
      Tab (a.main r) (B + K*wind r) ∧
      ∀ z : ℂ, l ≤ z.re → z.re ≤ b → ∀ t : ℝ,
      Tab (a.shade r t * cexp (-z*t)) (B + K*wind r - (l-1/2)*|t|) := by
  obtain ⟨C,K,hK,hC⟩ := a.bound
  obtain ⟨D,hD⟩ := s.lamp_bound (by linarith : 1 < b+l)
  let E := max C D
  refine ⟨Real.log 2 + (Real.log 2 + E),K, fun r => ?_⟩
  have ec : C ≤ E := le_max_left ..
  have ed : D ≤ E := le_max_right ..
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have kw := mul_nonneg hK (wind_nonneg r)
  have main : Tab (a.main r) (Real.log 2 + (E + K*wind r)) := by
    have h := hC r 0 le_rfl
    simp at h
    simpa using Tab.add ((hD r 0).mono (b := E+K*wind r) (by linarith))
      (h.neg.mono (by linarith))
  refine ⟨main.mono (by linarith),fun z hz hz' t => ?_⟩
  rcases le_total 0 t with ht|ht
  · have ht' : 0 ≤ rexp t - 1 := by linarith [Real.add_one_le_exp t]
    have e : a.shade r t = s.lamp r t - a.main r * rexp t + a.main r := by
      rw [shade,sill,max_eq_right ht']; push_cast; ring
    rw [e, abs_of_nonneg ht]
    refine ((Tab.add (a := Real.log 2 + E + K*wind r + t/2)
      ((hC r t ht).mono (by linarith))
      (main.mono (by linarith))).mul (tab_exp _)).mono ?_
    simp; nlinarith
  · have ht' : rexp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    rw [shade,sill,max_eq_left ht',Complex.ofReal_zero,mul_zero,sub_zero,abs_of_nonpos ht]
    refine ((hD _ _).mul (tab_exp _)).mono ?_
    simp; nlinarith

lemma shield_diff (hz : 1/2 < z.re) :
    DifferentiableAt ℂ (a.shield r) z := by
  obtain ⟨l,hl,hz'⟩ := exists_between hz
  obtain ⟨B,K,h⟩ := a.shaded hl (by linarith : 1 < z.re+1)
  unfold shield
  refine DifferentiableAt.add (differentiableAt_const _) (DifferentiableAt.mul
    (by fun_prop) (integral_diff (sub_pos.mpr hl) (B+K*wind r) ?_))
  filter_upwards [eventually_re hz', Complex.continuous_re.continuousAt.eventually
    (gt_mem_nhds (by linarith : z.re < z.re+1))] with w hw hw'
  exact ⟨a.shade_cont .., fun t => ⟨by fun_prop, (h r).2 w hw.le hw'.le t⟩⟩

lemma shield_bound {l b : ℝ} (hl : 1/2 < l) (hb : 1 < b) :
    ∃ C K, ∀ r, ∀ z : ℂ, l ≤ z.re → z.re ≤ b →
    Tab (a.shield r z) (C + K*wind r + 2*wind z.im) := by
  obtain ⟨B,K,h⟩ := a.shaded hl hb
  refine ⟨Real.log 2 + (2/(l-1/2)+2*b+B),K,fun r z hz hz' => ?_⟩
  rw [add_assoc (Real.log 2), add_assoc (Real.log 2)]
  apply Tab.add
  · exact (h r).1.mono (by
      linarith [wind_nonneg z.im, show 0 ≤ 2/(l-1/2) by have := sub_pos.mpr hl; positivity])
  refine (((tab_pylon _).mul (tab_pylon _)).mul
    (tab_integral (sub_pos.mpr hl) _ ((h r).2 z hz hz'))).mono ?_
  rw [Complex.sub_im,Complex.one_im, sub_zero,Complex.sub_re,Complex.one_re]
  linarith [(wind_le z.re).trans (abs_le.mpr ⟨by linarith,hz'⟩),
    (wind_le (z.re - 1)).trans (show |z.re - 1| ≤ b from abs_le.mpr ⟨by linarith,by linarith⟩)]

lemma shield_right (hz : 1 < z.re) :
    a.shield r z = z * (z-1) * (s.RS z * (cexp (-z * Complex.log (tilt r)) * Complex.Gamma z)) := by
  let f (w : ℂ) (t : ℝ) := (Set.Ioi 0).indicator (fun x : ℝ => cexp (w*x)) t
  have hf w (hw : w.re < 0) : Integrable (f w) :=
    (integrableOn_exp_mul_complex_Ioi hw 0).integrable_indicator measurableSet_Ioi
  have hi w (hw : w.re < 0) : ∫ t : ℝ, f w t = -1/w := by
    unfold f
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hw]
    simp
  obtain ⟨B,K,h⟩ := a.shaded (l := 1) (by norm_num) hz
  have hh := tab_integrable (by norm_num) _ (a.shade_cont ..) ((h r).2 z hz.le le_rfl)
  have hz1 : (1-z).re < 0 := by simp; linarith
  have hz0 : (-z).re < 0 := by simp; linarith
  have e : (fun t : ℝ => s.lamp r t * cexp (-z*t)) =
      fun t : ℝ => a.shade r t * cexp (-z*t) + a.main r * (f (1-z) t - f (-z) t) := by
    funext t
    rw [shade,sill]
    by_cases h : t ∈ Set.Ioi 0
    · rw [max_eq_right (sub_nonneg.mpr (Real.one_le_exp h.le))]
      simp only [f,Set.indicator_of_mem h]
      push_cast
      rw [show (1-z)*t = t + -z*t by ring,Complex.exp_add]; ring
    · rw [max_eq_left (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (not_lt.mp h)))]
      simp [f,h]
  have m := s.lamp_mellin r hz
  rw [e,integral_add hh (((hf _ hz1).sub' (hf _ hz0)).const_mul _),
    integral_const_mul, integral_sub (hf _ hz1) (hf _ hz0), hi _ hz1,hi _ hz0] at m
  have nz1 : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hz)
  have nz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  unfold shield
  rw [← m]
  field_simp
  ring

/-! ## UNTILT: continuation with polynomial bound -/

private lemma tilt_tab (hz : 1/2 < z.re) :
    Tab (cexp (z * Complex.log (tilt (-z.im))))
      (z.re * wind z.im + 1 - π/2 * |z.im|) := by
  have loss (x : ℝ) (hx : 0 < x) : (π/2 - Real.arctan x)*x ≤ 1 := by
    have h := Real.le_tan (Real.arctan_nonneg.mpr (inv_nonneg.mpr hx.le))
      (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, Real.arctan_inv_of_pos hx, ← one_div] at h
    exact (le_div_iff₀ hx).mp h
  apply (tab_exp _).mono
  rw [Complex.mul_re, Complex.log_re, Complex.log_im]
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (tilt (-z.im)).re by simp [tilt_re])))
  rw [← Real.arctan_tan h.1 h.2, Complex.tan_arg, tilt_re, div_one, show (tilt (-z.im)).im = z.im by simp [tilt]]
  have v : z.re * Real.log ‖tilt (-z.im)‖ ≤ z.re * wind z.im := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr (tilt_ne _)) ?_) (by linarith)
    grw [Complex.norm_le_abs_re_add_abs_im]
    simp [tilt]
  rcases lt_trichotomy z.im 0 with hn|hn|hn
  · specialize loss (-z.im) (by linarith)
    rw [Real.arctan_neg] at loss
    rw [abs_of_neg hn]
    linarith
  · simp [hn,tilt_zero]
  · rw [abs_of_pos hn]; linarith [loss _ hn]

def remove (z : ℂ) :=
  a.shield r z * ((Complex.Gamma z)⁻¹ * cexp (z * Complex.log (tilt r))) * z⁻¹

lemma removed (hz : 1 < z.re) : a.remove r z = (z-1) * s.RS z := by
  rw [remove,a.shield_right r hz,neg_mul,Complex.exp_neg]
  have nz : z ≠ 0 := by rintro rfl; norm_num at hz
  have ng := Complex.Gamma_ne_zero_of_re_pos (s := z) (by linarith)
  field_simp

private lemma analytic {z : ℂ} (hz : 1/2 < z.re) : AnalyticAt ℂ (a.remove r) z := by
  apply DifferentiableOn.analyticAt _ (Complex.continuous_re.continuousAt
    (lt_mem_nhds hz))
  intro w hw
  change 1/2 < w.re at hw
  have n : w ≠ 0 := by rintro rfl; norm_num at hw
  exact (((a.shield_diff _ hw).mul
    ((Complex.differentiable_one_div_Gamma _).mul (by fun_prop))).mul
    (differentiableAt_id.inv n)).differentiableWithinAt

def rank : s.Rank where
  F := a.remove 0
  eq_RS hz := a.removed 0 hz
  lit := by
    refine ⟨?_,fun _ h => (a.analytic _ h).differentiableAt,fun l b hl => ?_⟩
    · simpa [remove,shield,tilt_zero] using a.pos
    obtain ⟨C,K,h⟩ := a.shield_bound hl (lt_max_of_lt_right (show (1:ℝ)<2 by norm_num) :
      1 < max b 2)
    obtain ⟨D,g⟩ := gamma_est l b (by linarith)
    refine ⟨C+D+1+2,K+2+1/2,fun z zl zb => ?_⟩
    have hz := hl.trans_le zl
    have iz : Tab z⁻¹ 2 := by
      rw [Tab,norm_inv]
      apply le_trans _ (le_fee _)
      exact (inv_anti₀ (by norm_num) (hz.le.trans (Complex.re_le_norm z))).trans (by norm_num)
    have he : a.remove 0 z = a.remove (-z.im) z :=
      P1.BRS.prolong (fun _ => a.analytic _) (fun _ => a.analytic _)
        (fun _ hr => (a.removed _ hr).trans (a.removed _ hr).symm) hz
    rw [he]
    exact (((h _ _ zl (zb.trans (le_max_left ..))).mul
      ((g _ zl zb).2.mul (tilt_tab hz))).mul iz).mono (by rw [wind_neg]; linarith)

end Radiance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
