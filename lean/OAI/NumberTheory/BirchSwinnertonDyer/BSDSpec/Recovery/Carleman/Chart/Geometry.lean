module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Quadrant coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

/-! ## Branch selection via the quadrant -/

section Quad

variable {b p : ℂ}

lemma re_pos (hb : b ∈ quad) : 0 < b.re := hb.1
lemma im_neg (hb : b ∈ quad) : b.im < 0 := hb.2

lemma ne_zero (hb : b ∈ quad) : b ≠ 0 := by
  rintro rfl
  simpa using re_pos hb

lemma isOpen_quad : IsOpen quad :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im continuous_const)

lemma cube_im (b : ℂ) : (b^3).im = -b.im * (b.im^2 - 3*b.re^2) := by
  simp only [pow_succ, pow_zero, one_mul, mul_im, mul_re]
  ring

lemma cube_re (b : ℂ) : (b^3).re = b.re * (b.re^2 - 3*b.im^2) := by
  simp only [pow_succ, pow_zero, one_mul, mul_im, mul_re]
  ring

lemma cube_sector (hb : b ∈ quad) : b^3 ∈ sector := by
  have hr := re_pos hb
  have hi := im_neg hb
  change (b^3).re < 0 ∨ (b^3).im < 0
  rw [cube_re, cube_im]
  by_cases h : b.re^2 - 3*b.im^2 < 0
  · exact .inl (mul_neg_of_pos_of_neg hr h)
  · exact .inr (mul_neg_of_pos_of_neg (by linarith) (by nlinarith))

lemma of_cube_sector (hr : 0 ≤ b.re) (hi : b.im ≤ 0) (h : b^3 ∈ sector) : b ∈ quad := by
  change (b^3).re < 0 ∨ (b^3).im < 0 at h
  rw [cube_re, cube_im] at h
  constructor
  · refine hr.lt_of_ne ?_
    intro e
    simp [← e] at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg b.im)]
  · refine hi.lt_of_ne ?_
    intro e
    simp [e] at h
    exact not_lt_of_ge (by positivity) h

private lemma preconnected_sector : IsPreconnected sector := by
  change IsPreconnected ({p : ℂ | p.re < 0} ∪ {p : ℂ | p.im < 0})
  exact .union (-1-I) (by simp) (by simp)
    (convex_halfSpace_lt reLm.isLinear 0).isPreconnected
    (convex_halfSpace_lt imLm.isLinear 0).isPreconnected

private lemma strict (b : ℂ) : HasStrictDerivAt (fun b => b^3) (3*b^2) b := by
  simpa using hasStrictDerivAt_pow 3 b

private lemma closed_cube : IsClosedMap (fun b : ℂ => b^3) := by
  apply IsProperMap.isClosedMap
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨by fun_prop, ?_⟩
  rw [show cocompact ℂ = Bornology.cobounded ℂ from Metric.cobounded_eq_cocompact.symm,
    ← tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
  simp only [norm_pow]
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_norm_cocompact_atTop

lemma exists_quad (hp : p ∈ sector) : ∃ b ∈ quad, b^3 = p := by
  let U := (fun b : ℂ => b^3) '' quad
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨b,hb,rfl⟩
    rw [← (strict b).map_nhds_eq (by simp [ne_zero hb])]
    exact image_mem_map (isOpen_quad.mem_nhds hb)
  let V := (fun b : ℂ => b^3) '' {b | 0 ≤ b.re ∧ b.im ≤ 0}
  have hV : IsOpen Vᶜ := (closed_cube _
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_im continuous_const))).isOpen_compl
  have sub : sector ⊆ U ∪ Vᶜ := by
    intro p hp
    by_cases h : p ∈ V
    · obtain ⟨b,hb,rfl⟩ := h
      exact .inl ⟨b, of_cube_sector hb.1 hb.2 hp, rfl⟩
    · exact .inr h
  rcases sub hp with h|h
  · exact h
  · have h0 : 1-I ∈ quad := by simp [quad]
    obtain ⟨_, _, ⟨b,hb,rfl⟩, he⟩ := preconnected_sector _ _ hU hV sub
      ⟨_, cube_sector h0, _, h0, rfl⟩ ⟨_, hp, h⟩
    exact (he ⟨b, ⟨(re_pos hb).le, (im_neg hb).le⟩, rfl⟩).elim

/-- Polynomial sign test for the real part of the inverse on the quadrant. -/
def below (p : ℂ) (x : ℝ) : Prop :=
  x < 0 ∨
  (p.im < 0 ∧ ((2*x)^6 ≤ normSq p ∨
    (4*x^3-p.re)^3 ≤ (3*x)^3 * normSq p)) ∨
  (0 ≤ p.im ∧ (2*x)^6 ≤ normSq p ∧
    (3*x)^3 * normSq p ≤ (4*x^3-p.re)^3)

private def cubic (r x : ℝ) := 4*x^3 - 3*x*r^2

private lemma cubic_re (b : ℂ) : cubic ‖b‖ b.re = (b^3).re := by
  rw [cubic, ← normSq_eq_norm_sq, normSq_apply, cube_re]
  ring

private lemma lower (r : ℝ) : StrictAntiOn (cubic r) (Icc 0 (r/2)) := by
  intro x hx y hy h
  rcases hx with ⟨hx,hxr⟩
  rcases hy with ⟨hy,hyr⟩
  have h0 : 0 < 3*r^2 - 4*(x^2+x*y+y^2) := by nlinarith
  unfold cubic
  nlinarith [mul_pos (sub_pos.mpr h) h0]

private lemma upper (r : ℝ) (hr : 0 ≤ r) : StrictMonoOn (cubic r) (Ici (r/2)) := by
  intro x hx y hy h
  rw [mem_Ici] at hx hy
  have h0 : 0 < 4*(x^2+x*y+y^2) - 3*r^2 := by nlinarith
  unfold cubic
  nlinarith [mul_pos (sub_pos.mpr h) h0]

private lemma im_neg_iff (hb : b ∈ quad) : (b^3).im < 0 ↔ ‖b‖/2 < b.re := by
  rw [cube_im, mul_neg_iff]
  have hr := re_pos hb
  have hi : 0 < -b.im := by linarith [im_neg hb]
  have n : ‖b‖^2 = b.re*b.re + b.im*b.im := by rw [← normSq_eq_norm_sq, normSq_apply]
  simp [hi, hi.not_gt]
  constructor <;> intro h <;> nlinarith [norm_nonneg b]

lemma below_cube (hb : b ∈ quad) (x : ℝ) : below (b^3) x ↔ x ≤ b.re := by
  have hr := re_pos hb
  rw [below]
  rcases lt_or_ge x 0 with hx|hx
  · exact iff_of_true (.inl hx) (by linarith)
  rw [or_iff_right (not_lt_of_ge hx)]
  have hn : normSq (b^3) = ‖b‖^6 := by rw [normSq_eq_norm_sq, norm_pow]; ring
  rw [hn, pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2*x) (by positivity) (by decide),
    show 2*x ≤ ‖b‖ ↔ x ≤ ‖b‖/2 from by constructor <;> intro h <;> linarith,
    show (3*x)^3 * ‖b‖^6 = (3*x*‖b‖^2)^3 from by ring,
    Odd.pow_le_pow (by decide : Odd 3), Odd.pow_le_pow (by decide : Odd 3)]
  rw [sub_le_comm, le_sub_comm, ← cubic_re]
  rcases lt_or_ge (b^3).im 0 with h|h
  · simp only [h, h.not_ge, true_and, false_and, or_false]
    have h' := (im_neg_iff hb).mp h
    rcases le_or_gt x (‖b‖/2) with l|l
    · exact iff_of_true (.inl l) (by linarith)
    · rw [or_iff_right l.not_ge]
      exact (upper _ (norm_nonneg b)).le_iff_le l.le h'.le
  · simp only [h, h.not_gt, false_and, true_and, false_or]
    have h' : b.re ≤ ‖b‖/2 := le_of_not_gt (mt (im_neg_iff hb).mpr h.not_gt)
    rcases le_or_gt x (‖b‖/2) with l|l
    · rw [and_iff_right l]
      exact (lower _).le_iff_ge ⟨hr.le,h'⟩ ⟨hx,l⟩
    · exact iff_of_false (fun he => l.not_ge he.1) (by intro he; linarith)

lemma below_turn (hb : b ∈ quad) (x : ℝ) :
    below ⟨(b^3).im,(b^3).re⟩ x ↔ x ≤ -b.im := by
  let u : ℂ := ⟨-b.im, -b.re⟩
  have hu : u ∈ quad := ⟨neg_pos.mpr (im_neg hb), neg_neg_of_pos (re_pos hb)⟩
  have e : u^3 = ⟨(b^3).im,(b^3).re⟩ := by
    apply Complex.ext <;> simp [cube_im,cube_re,u]
  rw [← e]
  exact below_cube hu _

lemma cube_inj {b' : ℂ} (hb : b ∈ quad) (hb' : b' ∈ quad)
    (e : b^3 = b'^3) : b = b' := by
  have h1 (x) : x ≤ b.re ↔ x ≤ b'.re := by rw [← below_cube hb, ← below_cube hb', e]
  have h2 (x) : x ≤ -b.im ↔ x ≤ -b'.im := by rw [← below_turn hb, ← below_turn hb', e]
  exact Complex.ext
    (le_antisymm ((h1 _).mp le_rfl) ((h1 _).mpr le_rfl))
    (neg_injective (le_antisymm ((h2 _).mp le_rfl) ((h2 _).mpr le_rfl)))

lemma root3_spec (hp : p ∈ sector) : root3 p ∈ quad ∧ root3 p ^ 3 = p := by
  rw [root3, _root_.dite_eq_left (exists_quad hp)]
  exact (exists_quad hp).choose_spec

lemma root3_out (hp : p ∉ sector) : root3 p = 0 := by
  rw [root3, _root_.dite_eq_right]
  rintro ⟨b,hb,rfl⟩
  exact hp (cube_sector hb)

lemma root3_cube (hb : b ∈ quad) : root3 (b^3) = b :=
  cube_inj (root3_spec (cube_sector hb)).1 hb (root3_spec (cube_sector hb)).2

lemma root3_deriv (hp : p ∈ sector) :
    HasDerivAt root3 (3*root3 p ^ 2)⁻¹ p := by
  obtain ⟨b,hb,rfl⟩ := exists_quad hp
  rw [root3_cube hb]
  apply HasStrictDerivAt.hasDerivAt
  apply (strict b).to_local_left_inverse (by simp [ne_zero hb])
  filter_upwards [isOpen_quad.mem_nhds hb] with b hb
  exact root3_cube hb

end Quad

/-! ## Geometry and estimates for the conformal map -/

section Geometry

lemma isOpen_domain : IsOpen domain :=
  (isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt continuous_const continuous_re)

variable {t : ℂ}

private lemma corner : -I ∉ domain := by simp [domain]

private lemma denom (ht : t ∈ domain) : t + I ≠ 0 :=
  fun h => corner (eq_neg_of_add_eq_zero_left h ▸ ht)

def psi (p : ℂ) := I * (1+p) / (1-p)

lemma frac_im (t : ℂ) : (frac t).im = -(2*t.re) / normSq (t+I) := by
  simp [frac, div_im]
  ring

lemma frac_re (t : ℂ) : (frac t).re = (‖t‖^2-1) / normSq (t+I) := by
  simp only [frac, div_re, add_re, add_im, sub_re, sub_im, I_re, I_im,
    ← normSq_eq_norm_sq, normSq_apply t]
  ring

lemma frac_sector : frac t ∈ sector ↔ t ∈ domain := by
  by_cases h0 : t + I = 0
  · rw [eq_neg_of_add_eq_zero_left h0]
    exact iff_of_false (by simp [frac, sector]) corner
  have hpos := normSq_pos.mpr h0
  change (frac t).re < 0 ∨ (frac t).im < 0 ↔ ‖t‖ < 1 ∨ 0 < t.re
  rw [frac_im, frac_re, div_lt_iff₀ hpos, div_lt_iff₀ hpos]
  apply or_congr
  · constructor <;> intro <;> nlinarith [norm_nonneg t]
  · constructor <;> intro <;> linarith

lemma frac_lower : (frac t).im < 0 ↔ 0 < t.re := by
  by_cases h0 : t + I = 0
  · rw [eq_neg_of_add_eq_zero_left h0, frac_im]; simp
  rw [frac_im, div_lt_iff₀ (normSq_pos.mpr h0)]
  constructor <;> intro <;> linarith

lemma norm_frac (ht : t ∈ domain) : ‖frac t‖ = 1 ↔ t.im = 0 := by
  rw [frac, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (denom ht)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, add_re, sub_im, add_im, I_re, I_im]
  constructor <;> intro <;> linarith

variable {p b : ℂ}

lemma psi_denom (hp : p ∈ sector) : 1-p ≠ 0 :=
  fun h => (by simp [sector] : 1 ∉ sector) (sub_eq_zero.mp h ▸ hp)

lemma psi_frac (ht : t ∈ domain) : psi (frac t) = t := by
  rw [psi, div_eq_iff (psi_denom (frac_sector.mpr ht)), frac]
  field_simp [denom ht]
  ring

lemma frac_psi (hp : p ∈ sector) : frac (psi p) = p := by
  have hd := psi_denom hp
  have : psi p + I = 2*I/(1-p) := by
    rw [psi]
    field_simp
    ring
  rw [frac, this, psi]
  field_simp [I_ne_zero]
  ring

lemma w_quad (ht : t ∈ domain) : w t ∈ quad :=
  (root3_spec (frac_sector.mpr ht)).1

lemma cube_w (ht : t ∈ domain) : w t ^ 3 = frac t :=
  (root3_spec (frac_sector.mpr ht)).2

lemma cross (ht : t ∈ domain) : w t ^ 3 * (t+I) = t-I := by
  rw [cube_w ht]
  exact div_mul_cancel₀ _ (denom ht)

lemma w_out (ht : t ∉ domain) : w t = 0 :=
  root3_out (mt frac_sector.mp ht)

lemma cross_norm (ht : t ∈ domain) : ‖w t‖^3 * ‖t+I‖ = ‖t-I‖ := by
  rw [← cross ht, norm_mul, norm_pow]

lemma t_of_w (ht : t ∈ domain) : psi (w t ^ 3) = t := by
  rw [cube_w ht, psi_frac ht]

lemma w_pos (ht : t ∈ domain) : 0 < ‖w t‖ :=
  norm_pos_iff.mpr (ne_zero (w_quad ht))

lemma surj_w (hb : b ∈ quad) : ∃ t ∈ domain, w t = b := by
  have hp := cube_sector hb
  exact ⟨psi (b^3), frac_sector.mp (by rw [frac_psi hp]; exact hp), by
    rw [w, frac_psi hp, root3_cube hb]⟩

lemma sq_lower (hb : b ∈ quad) : (b^2).im < 0 := by
  rw [sq, mul_im]
  nlinarith [re_pos hb, im_neg hb]

lemma surj_sq (hp : p.im < 0) : ∃ b ∈ quad, b^2 = p := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  let b := exp (log p / 2)
  have hb : b^2 = p := by
    dsimp [b]
    rw [sq, ← exp_add, add_halves, exp_log hn]
  rw [←hb, sq, mul_im] at hp
  rcases mul_neg_iff.mp (show b.re * b.im < 0 by linarith) with h|h
  · exact ⟨b,h,hb⟩
  · exact ⟨-b, by simpa [quad], by rw [neg_sq, hb]⟩

lemma sq_sector (hb : b ∈ quad) : b^2 ∈ sector := Or.inr (sq_lower hb)

lemma analytic_g : AnalyticOnNhd ℂ g domain := by
  refine DifferentiableOn.analyticOnNhd (fun t ht => ?_) isOpen_domain
  have hf : DifferentiableAt ℂ frac t :=
    (differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I) (denom ht)
  have hw : DifferentiableAt ℂ w t :=
    (root3_deriv (frac_sector.mpr ht)).differentiableAt.comp t hf
  exact ((((hw.pow 2).const_add _).div ((hw.pow 2).const_sub _) (psi_denom (sq_sector (w_quad ht)))).const_mul
    _).differentiableWithinAt

lemma g_psi (t : ℂ) : g t = 2/3 * psi (w t ^ 2) := by
  rw [g, psi]
  ring

lemma g_pos (ht : t ∈ domain) : 0 < (g t).re := by
  have hw := w_quad ht
  have h : 0 < (psi (w t ^ 2)).re := frac_lower.mp (by
    rw [frac_psi (sq_sector hw)]
    exact sq_lower hw)
  rw [g_psi, mul_re]
  norm_num
  positivity

lemma surj_g {z : ℂ} (hz : 0 < z.re) : ∃ t ∈ domain, g t = z := by
  have h : 0 < (3/2*z).re := by rw [mul_re]; norm_num; positivity
  obtain ⟨b,hb,he⟩ := surj_sq (frac_lower.mpr h)
  obtain ⟨t,ht,rfl⟩ := surj_w hb
  refine ⟨t,ht,?_⟩
  rw [g_psi, he, psi_frac (Or.inr h)]
  ring

lemma g_out (ht : t ∉ domain) : g t = 2*I/3 := by
  simp [g, w_out ht]

end Geometry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart
