module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.DisplacementKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Corr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Oriented part of γ

Integrability of the kernel handles even touching supports of compact
BV disjoint seams; via Lipschitz continuity of the correlation. Taking
positive times (and half the time-zero measure) composes well with the
logarithmic derivative expression, and the complementary half follows by
symmetry. Also: spectral side conversion for shifts (`central`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement

open P1 Common _root_.MeasureTheory MeasureTheory Set
open scoped Real ComplexConjugate ENNReal

def selector (t : ℝ) := if t = 0 then (1/2 : ℝ) else if 0 < t then 1 else 0

lemma selector_neg (t : ℝ) : selector (-t) = 1 - selector t := by
  unfold selector
  split_ifs <;> try linarith
  all_goals exfalso; grind

lemma selector_mem (t : ℝ) : selector t ∈ Icc 0 1 := by
  unfold selector; split_ifs <;> norm_num

lemma measurable_selector : Measurable selector :=
  measurable_const.ite (measurableSet_singleton _) (measurable_const.ite measurableSet_Ioi measurable_const)

structure Off (F : Level) (p q : Profile) : Prop where
  hp : p.Phase F
  hq : q.Phase F
  hd : ∀ᵐ x, p x * q x = 0

namespace Off

variable {F : Level} {p q : Profile}

lemma measurable_wave : Measurable (wave F p q) :=
  (measurable_kernel F p q).stronglyMeasurable.integral_prod_left'.measurable

lemma wave_inv (y : F.Time) :
    wave F q p y⁻¹ = y.R * wave F p q y := by
  rw [wave, ← integral_mul_right_eq_self _ y, wave, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [TimeType.mul_R, mul_inv_cancel_right]
  ring

lemma point_central : (Law.point (1 : F.G)).IsCentral := by
  classical
  intro x g
  simp [Law.point_apply, mul_inv_eq_one]

variable (h : Off F p q)
include h

lemma flip : Off F q p := ⟨h.hq, h.hp, by simpa only [mul_comm] using h.hd⟩

lemma nonneg (y : F.Time) : 0 ≤ wave F p q y :=
  wave_nonneg F h.hp.nonneg h.hq.nonneg y

lemma wave_one : wave F p q 1 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(h.hp.level.ae_down_iff h.hq.level (fun x y ↦ x*y=0)).mpr h.hd] with x hx
  rw [Pi.zero_apply, mul_one, mul_assoc, hx, mul_zero]

lemma compact : HasCompactSupport (wave F p q) := by
  obtain ⟨R,hR⟩ := wave_support F h.hp.compact h.hq.compact
  exact .of_support_subset_isCompact (TimeType.isCompact_preimage_t (s := Icc (-R) R) isCompact_Icc)
    (fun y hy ↦ abs_le.mp (le_of_not_gt fun e ↦ hy (hR y e)))

lemma linear : ∃ C, ∀ t, |wave F p q ⟨t,1⟩| ≤ C * |t| := by
  obtain ⟨R,hR⟩ := wave_support F h.hp.compact h.hq.compact
  obtain ⟨D,hD⟩ := (test h.hp).lipschitz_corr (test h.hq)
  let L := Law.point (1 : F.G)
  let f := corr L (p.signalDown F) (q.signalDown F)
  have e (t) : Real.exp (-t/2) * f t = wave F p q ⟨t,1⟩ := by
    simpa using corr_wave F p q point_central t
  have e₀ := e 0
  change _ = wave F p q 1 at e₀
  simp only [neg_zero, zero_div, Real.exp_zero, one_mul, h.wave_one] at e₀
  refine ⟨Real.exp (R/2)*D, fun t ↦ ?_⟩
  by_cases ht : R < |t|
  · rw [hR _ ht]; simp only [abs_zero]; positivity
  rw [← e, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  gcongr
  · exact (neg_le_abs t).trans (not_lt.mp ht)
  · simpa [← Real.dist_eq, e₀] using
      (show dist (f t) (f 0) ≤ D * dist t 0 from (hD L).dist_le_mul t 0)

lemma integrable_wave : Integrable (wave F p q) (gammaTotal F) := by
  obtain ⟨_,hc⟩ := wave_bounded F p q
  obtain ⟨_,hd⟩ := h.linear
  exact integrable_gammaTotal F measurable_wave h.compact hc hd

lemma integrable_wave_local (w : Place F) : Integrable (wave F p q) (gamma F w) := by
  obtain ⟨_,hc⟩ := wave_bounded F p q
  obtain ⟨_,hd⟩ := h.linear
  exact integrable_gamma F w measurable_wave h.compact hc hd

lemma integrable_kernel :
    Integrable (kernel F p q) (volume.prod (gammaTotal F)) := by
  refine (integrable_prod_iff' (measurable_kernel F p q).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (wave_integrable F p q), ?_⟩
  simp only [Real.norm_of_nonneg (kernel_nonneg h.hp.nonneg h.hq.nonneg _)]
  exact h.integrable_wave

end Off

variable (F : Level) (p q : Profile)

def front (y : F.Time) := selector y.t * wave F p q y

lemma integrable_front_of {μ : Measure F.Time} (hi : Integrable (wave F p q) μ) :
    Integrable (front F p q) μ := by
  apply hi.bdd_mul (c := 1) (measurable_selector.comp TimeType.measurable_t).aestronglyMeasurable
  filter_upwards with y
  rw [Function.comp_apply, Real.norm_of_nonneg (selector_mem _).1]
  exact (selector_mem _).2

def half : ℝ := ∫ y, front F p q y ∂gammaTotal F

variable {F p q}

private lemma total_inv {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂gammaTotal F) =
      ∫⁻ x, f x ∂gammaTotal F := by
  rw [lintegral_gammaTotal, lintegral_gammaTotal]
  simp only [lintegral_gamma_inv F _ hf]

namespace Off
variable (h : Off F p q)
include h

lemma integrable_front : Integrable (front F p q) (gammaTotal F) :=
  integrable_front_of F p q h.integrable_wave

lemma integrable_front_local (w : Place F) : Integrable (front F p q) (gamma F w) :=
  integrable_front_of F p q (h.integrable_wave_local w)

lemma integral_kernel :
    (∫ z, kernel F p q z ∂volume.prod (gammaTotal F)) = half F p q + half F q p := by
  rw [integral_prod_symm _ h.integrable_kernel]
  change (∫ y, wave F p q y ∂gammaTotal F) = _
  rw [half, half, ← sub_eq_iff_eq_add', ← integral_sub h.integrable_wave h.integrable_front]
  have ha (y) : 0 ≤ wave F p q y - front F p q y :=
    sub_nonneg.mpr (mul_le_of_le_one_left (h.nonneg _) (selector_mem _).2)
  have hb (y) : 0 ≤ front F q p y := mul_nonneg (selector_mem _).1 (h.flip.nonneg _)
  have hm : Measurable (front F q p) :=
    (measurable_selector.comp TimeType.measurable_t).mul measurable_wave
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg ha) (integral_nonneg hb)]
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_wave.sub' h.integrable_front) (ae_of_all _ ha),
    ofReal_integral_eq_lintegral_ofReal h.flip.integrable_front (ae_of_all _ hb),
    ← total_inv hm.ennreal_ofReal]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul y⁻¹.R_pos.le, front, front, wave_inv, TimeType.inv_R, TimeType.inv_t,
    selector_neg, mul_left_comm y.R⁻¹, inv_mul_cancel_left₀ (TimeType.R_ne_zero _)]
  ring_nf

end Off

/-! ## Central law bridge -/

variable (F p q)

def sheet (r : Irr F.G) (y : ℝ) : ℂ :=
  weilH r (q.signalDown F) (p.signalDown F) (center y) / (2 * π)

def pulse (r : Irr F.G) (t : ℝ) : ℂ :=
  ∫ y, Complex.exp (-center y * t) * sheet F p q r y

lemma pulse_zero (r : Irr F.G) : pulse F p q r 0 = ∫ y, sheet F p q r y := by simp [pulse]

variable {F p q}
namespace Off
variable (h : Off F p q)
include h

lemma integrable_sheet (r : Irr F.G) : Integrable (sheet F p q r) := by
  unfold sheet weilH
  simp only [conj_center, one_sub_center, neg_neg]
  exact ((test h.hp).integrable_fourier_pair (test h.hq) r).div_const _

lemma central {L : Law F.G} (hL : L.IsCentral) (t : ℝ) :
    ∑ r : Irr F.G, L.expect r.char * pulse F p q r t =
      ↑(L.expect fun g ↦ wave F p q ⟨t,g⟩) := by
  rw [← corr_wave F p q hL, Complex.ofReal_mul, (test h.hp).corr_formula (test h.hq) hL,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_div_assoc, mul_left_comm (↑(Real.exp _) : ℂ)]
  congr 1
  rw [pulse, ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [sheet, weilH, conj_center, one_sub_center, neg_neg, Complex.ofReal_exp]
  rw [show -P1.center y * t = ↑(-t/2 : ℝ) + -Complex.I * y * t by
    unfold P1.center; push_cast; ring, Complex.exp_add]
  ring

lemma pulse_dim (t : ℝ) :
    ∑ r : Irr F.G, r.d * pulse F p q r t = ↑(wave F p q ⟨t,1⟩) := by
  simpa [Irr.char_one] using h.central point_central t

lemma pulse_cancel :
    ∑ r : Irr F.G, r.d * pulse F p q r 0 = 0 := by
  rw [h.pulse_dim, show (⟨0,1⟩ : F.Time) = 1 from rfl, h.wave_one, Complex.ofReal_zero]

end Off
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement
