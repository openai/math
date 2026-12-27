module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Interface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import Mathlib.Analysis.Complex.Schwarz

/-!
# Pointwise control of queries

From global area bound to polynomial bound with clearance; tolerance for
displacement to a nearby query point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

open Probe Filter Metric Real MeasureTheory

lemma Probe.analytic_bound {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r)) :
    ‖f z‖ ≤ (∫ w in closedBall z r, ‖f w‖) / (π * r^2) := by
  have hi : IntegrableOn f (closedBall z r) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have he : (∫ w in closedBall z r, f w) = (π*r^2:ℝ) • f z := by
    apply Complex.ext
    · rw [Complex.real_smul, Complex.re_ofReal_mul]
      refine (integral_re hi).symm.trans ?_
      exact BSD.P3.Potential.integral_harmonic_closedBall hr
        (fun w hw => (hf w hw).harmonicAt_re)
    · rw [Complex.real_smul, Complex.im_ofReal_mul]
      refine (integral_im hi).symm.trans ?_
      exact BSD.P3.Potential.integral_harmonic_closedBall hr
        (fun w hw => (hf w hw).harmonicAt_im)
  rw [le_div_iff₀' (by positivity)]
  convert! norm_integral_le_integral_norm f
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]

namespace Target

variable (T : Target)

lemma area_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ w in closedBall 0 R, ‖T.Q w‖) ≤ π * C * R^3 := by
  obtain ⟨c,hc,h⟩ := T.spectrum.mean.exists_pos
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and h.bound)
  have hA1 := (hA _ le_rfl).1
  have hA0 : 0 < A := by linarith
  refine ⟨c*A^3,by positivity,fun R hR1 => ?_⟩
  obtain ⟨_,hr⟩ := hA (A*R) (le_mul_of_one_le_right hA0.le hR1)
  have hR0 : 0 < R := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)] at hr
  refine le_trans ?_ (hr.trans_eq (by ring))
  exact setIntegral_mono_set
    (T.spectrum.integrable.integrableOn_isCompact (isCompact_closedBall ..)).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (closedBall_subset_closedBall (le_mul_of_one_le_left hR0.le hA1)))

/-- Pointwise log-derivative bound with clearance. -/
lemma Q_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∀ d : ℝ, 0 < d → d ≤ 1 →
      (∀ a ∈ T.poles, d ≤ dist z a) → ‖T.Q z‖ ≤ C * (1+‖z‖)^3 / d^2 := by
  obtain ⟨C,hC,h⟩ := T.area_bound
  refine ⟨4*C, by positivity, fun z d hd hd1 hz => ?_⟩
  have hd' : 0 < d/2 := by positivity
  have hs : closedBall z (d/2) ⊆ T.polesᶜ := by
    intro w hw hp
    have := hz w hp
    have : dist w z ≤ d/2 := hw
    linarith [dist_comm z w]
  refine (analytic_bound hd' (T.spectrum.analytic.mono hs)).trans ?_
  have ht : closedBall z (d/2) ⊆ closedBall (0:ℂ) (1+‖z‖) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  refine (div_le_div_of_nonneg_right ((setIntegral_mono_set
    (T.spectrum.integrable.integrableOn_isCompact (isCompact_closedBall ..)).norm
    (Eventually.of_forall fun _ => norm_nonneg _) (.of_forall fun _ h => ht h)).trans
      (h _ (by simp))) (by positivity)).trans_eq ?_
  field_simp; norm_num

end Target

namespace Probe
open FP

variable {α : Type} {T : Target} {h : ℕ → ℝ} {C C' : ℝ} {θ : ℕ → α}
  {a : (ℕ × α) × Gauss → Gauss}

private lemma displacement (K : ℝ) (hp : Pace h) (hc : C < C') :
    ∀ᶠ b : ℕ in atTop, let x := ((2:ℝ)^(b^4))⁻¹
      x < 1/(2*(b:ℝ)) ∧ x < C'-C ∧ K * (b:ℝ)^12 * x ≤ Real.exp (-h b)/2 := by
  have e (d : ℕ) := (tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have e' := (e 12).const_mul K
  rw [mul_zero] at e'
  filter_upwards [hp.upper, eventually_ge_atTop 2,
    (e 1).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (e 0).eventually (gt_mem_nhds (sub_pos.mpr hc)),
    e'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with b hb b2 e1 e0 e12
  simp only [Function.comp_apply,pow_one,pow_zero,one_mul] at e1 e0 e12
  have b2 : (2:ℝ) ≤ b := by exact_mod_cast b2
  have key : ((2:ℝ)^(b^4))⁻¹ ≤ exp (- (b:ℝ)) * exp (- (b:ℝ)^2) := by
    rw [← exp_log (by positivity : 0 < ((2:ℝ)^(b^4))⁻¹)]
    rw [← exp_add, exp_le_exp, log_inv, log_pow, Nat.cast_pow]
    have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hlog
    clear * - hlog b2
    nlinarith [show (2:ℝ)^2 ≤ (b:ℝ)^2 by gcongr,
      mul_nonneg (show 0 ≤ (b:ℝ)^2 - (2:ℝ)^2 by nlinarith) (sq_nonneg (b:ℝ)),
      mul_nonneg (show 0 ≤ log 2 - 1/2 by linarith) (show 0 ≤ (b:ℝ)^4 by positivity)]
  have hle := key.trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
  have hb0 : (0:ℝ) < b := by linarith only [b2]
  refine ⟨hle.trans_lt ?_,hle.trans_lt e0,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [e1]
  · rcases le_total 0 K with hk|hk
    · refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
      rw [← mul_assoc,mul_assoc K ((b:ℝ)^12) _]
      exact (mul_le_mul_of_nonneg_right e12.le (by positivity)).trans (by
        linarith only [exp_le_exp.mpr (neg_le_neg hb)])
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hk (by positivity)) (by positivity)) (by positivity)

/-- Criterion via accuracy at exact queries in a slightly larger corridor. -/
lemma Good.of_exact (hp : Pace h) (hc : C < C')
    (ha : ∀ᶠ b : ℕ in atTop, ∀ q : Gauss,
      -C' ≤ (embed q).re → |(embed q).im| ≤ C' → ‖embed q‖ ≤ 2 * (b:ℝ)^3 + 1 →
      (∀ p ∈ T.poles, 1 / (2*(b:ℝ)) ≤ dist (embed q) p) →
      ‖embed (a ((b, θ b), q)) - T.Q (embed q)‖ ≤ Real.exp (-h b)/2) :
    Good T C θ a h := by
  obtain ⟨K,hK,hQ⟩ := T.Q_bound
  filter_upwards [ha, eventually_ge_atTop 1, displacement (1024*K) hp hc] with b hb hb1 dx
  intro z hz q hq
  obtain ⟨dr,dc,de⟩ := dx
  let d := 1/(2*(b:ℝ))
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb1
  have b0 : (0:ℝ) < b := by linarith only [b1]
  have b3 : (1:ℝ) ≤ (b:ℝ)^3 := one_le_pow₀ b1
  have d0 : 0 < d := by unfold d; positivity
  have d1 : d ≤ 1 := one_div_le_one_div_of_le one_pos
    (by linarith only [b1] : 1 ≤ 2*(b:ℝ)) |>.trans (by norm_num)
  rw [← dist_eq_norm_sub] at hq
  have hqd : embed q ∈ ball z d := hq.trans_lt dr

  have clear (w) (hw : w ∈ ball z d) (p) (hp : p ∈ T.poles) : d ≤ dist w p := by
    have hw : dist z w < d := (dist_comm _ _).trans_lt hw
    have : 2*d ≤ dist z p := le_trans (by unfold d; apply le_of_eq; field_simp) (hz.clear p hp)
    linarith only [hw, this, dist_triangle z w p]
  have norm (w) (hw : w ∈ ball z d) : ‖w‖ ≤ 2 * (b:ℝ)^3 + 1 := by
    rw [mem_ball] at hw
    have := dist_triangle w z 0
    simp only [dist_zero_right] at this
    linarith only [this, hw, hz.norm, d1, b3]
  have bd (w) (hw : w ∈ ball z d) : ‖T.Q w‖ ≤ 256*K*(b:ℝ)^11 := by
    refine (hQ _ _ d0 d1 (clear w hw)).trans ?_
    calc
      _ ≤ K * (4*(b:ℝ)^3)^3 / d^2 := by
        gcongr; linarith only [b3, norm w hw]
      _ = _ := by unfold d; field_simp; ring
  have hass : DifferentiableOn ℂ T.Q (ball z d) :=
    (T.spectrum.analytic.mono (show ball z d ⊆ T.polesᶜ from fun w hw hp =>
      (d0.trans_le (clear w hw w hp)).ne' (dist_self w))).differentiableOn
  have hm : Set.MapsTo T.Q (ball z d) (closedBall (T.Q z) (512*K*(b:ℝ)^11)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le ..).trans (by linarith only [bd w hw, bd z (mem_ball_self d0)])

  have hl : dist (T.Q (embed q)) (T.Q z) ≤ Real.exp (-h b)/2 := by
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball hass hm hqd).trans ?_
    rw [show 512*K*(b:ℝ)^11/d = 1024*K*(b:ℝ)^12 by unfold d; field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans de
  have c : ‖embed q - z‖ ≤ C' - C := by rw [←dist_eq_norm_sub]; exact hq.trans dc.le
  have cr := abs_le.mp ((Complex.abs_re_le_norm _).trans c)
  have ci := abs_le.mp ((Complex.abs_im_le_norm _).trans c)
  rw [Complex.sub_re] at cr
  rw [Complex.sub_im] at ci
  have he := hb q (by linarith only [cr.1, hz.re]) (by
    rw [abs_le]
    constructor <;> linarith only [ci.1,ci.2, (abs_le.mp hz.im).1,(abs_le.mp hz.im).2])
    (norm _ hqd) (clear _ hqd)
  rw [← dist_eq_norm_sub] at he ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add he hl).trans (by linarith only))

end Probe

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
