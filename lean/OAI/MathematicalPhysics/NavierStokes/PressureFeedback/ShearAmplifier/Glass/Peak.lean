module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Kick
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics

/-!
# Lens profile

Paper III §RK. Sharp moving through-gate profile in the terminal
flag. The kick centers the pole exactly. We don't use a single
straight-line approximation across the whole sleeve.

* In pivot coordinates, identify the `LD` drift amidst controlled errors
* In the final tilt, spin the rate and recover height and angle
* Near the focus: tracking and monotonicity up to a short central window
* Away: separation in the pivot chart; also pays low-time costs through handoff

The shape estimates are on the short path, with no preparatory perturbations
and assuming full dosage.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

variable [Trip]
open Trip Beam GramTriple Loom Spin

variable {s t : 𝓡}

omit p [HarmonicTransfer.FarApart] [Trip] in
private lemma drift_product (x y a b : 𝓡) :
    x * y - a * b = (x - a) * y + a * (y - b) := by rw [sub_mul, mul_sub, sub_add_sub_cancel]

omit [HarmonicTransfer.FarApart] in
/-- On a short log-rate dial segment. -/
lemma Dial.relative {f v} (d : Dial f v) (hs : s ∈ road) (ht : t ∈ road)
    {m : ℝ} (pos : 0 < m) (dur : m * ‖t - s‖ < 1)
    (rate : ∀ u ∈ uIcc s t, ‖v u‖ ≤ m * ‖f u‖) :
    ‖f t‖ = ‖f s‖ ∧ ‖f t - f s‖ ≤ m * ‖t - s‖ * ‖f s‖ := by
  obtain ⟨u, hu, e⟩ := d.step hs ht
  have h := d.flat hs (subroad hs ht hu) pos
    (by trop [dur, pos, col_step hu])
    (fun _ hx => rate _ (uIcc_subset_uIcc left_mem_uIcc hu hx))
  exact ⟨d.flat hs ht pos dur rate, by rw [e]; trop [h, pos, rate u hu]⟩

namespace Fix

variable (d : Fix)

/-- Wind driving the angular rate `phi`. Doesn't always dominate: D varies. -/
def W (t) := d.L * (d.o.g α t).D

/-- Real displacement from the pole line in pivot coordinates, normalized by
imaginary height. Small near center, large enough out in either wing. -/
def w (t) := d.X t / (d.gP t).r

/-- Background strain budget. -/
abbrev tax (t) := max 1 ‖d.o.A t‖

/-- Final shape paired with its clock. -/
def state (t : 𝓡) : State := (d.g₂ t, pathT d.g₂ t)

abbrev k (t) := height d.focus (d.state t)

namespace Law

variable {d} (H : d.Law)
include H

lemma budget (ht : t ∈ road) : d.tax t ≤ cap 351 :=
  max_le (by tfast) (H.true.day t ht).strain

lemma reserve (ht : t ∈ road) (high : Chart.H ≤ R t) :
    d.tax t ≤ slow 208.5 :=
  max_le (by tfast) (H.true.chill t ht (le_trans (by tfast) high)).strain

lemma wind (ht : t ∈ road) :
    Band ‖d.W t‖ (‖S‖ / R t) (cap 602) := by
  unfold W
  constructor <;> trop [H.power, (H.true.all .base ht).D]

lemma wind_pos (ht : t ∈ road) : 0 < d.W t :=
  mul_pos H.bright ((H.true.moves α).pos _ ht).2

omit [HarmonicTransfer.FarApart] in
lemma vane (ht : t ∈ road) :
    ‖phi (d.g₁ t) (d.v₁ t) - d.W t‖ ≤ d.tax t ∧
    ‖rho (d.g₁ t) (d.v₁ t)‖ ≤ d.tax t := by
  rw [H.paid ht, v₁, drift ((H.true.moves α).pos t ht), W, add_sub_cancel_right,
    inject, rho_shift]
  unfold phi rho
  constructor <;> trop [H.true.rates α ht]

lemma level (ht : t ∈ road) (late : gate ≤ t) :
    ‖cos (d.g₁ t) d.pivot - 1‖ ≤ spn (-2) ∧ ‖sin (d.g₁ t) d.pivot‖ ≤ spn (-2) :=
  phase_near (H.rolls₁.pos t ht) d.pivot_det (by constructor <;> tfast)
    (by trop [H.saturated ht late])

lemma level_cost (ht : t ∈ road) :
    ‖(cos (d.g₁ t) d.pivot - 1) * d.W t‖ ≤ 1 ∧
    ‖sin (d.g₁ t) d.pivot * d.W t‖ ≤ 1 := by
  rcases le_total gate t with l | e
  · constructor <;> trop [H.wind ht, H.level ht l]
  · constructor <;> trop [H.wind ht, before_gate e]

lemma pivot_rate (ht : t ∈ road) :
    ‖phi (d.gP t) (d.vP t) - d.W t‖ ≤ d.tax t ∧
    ‖rho (d.gP t) (d.vP t)‖ ≤ d.tax t := by
  rw [H.spun ht, vP, rotate_phi (H.rolls₁.pos _ ht) d.pivot_det,
    rotate_rho (H.rolls₁.pos _ ht) d.pivot_det]
  constructor
  · rw [show ∀ c a p x : 𝓡, c * a + p - x = c * (a - x) + p + (c - 1) * x by intros; ring]
    trop [H.level_cost ht, H.vane ht]
  · trop [H.level_cost ht, H.vane ht]

lemma kick_rate (ht : t ∈ road) :
    ‖phi (d.gK t) (d.vK t) - d.W t‖ ≤ d.tax t ∧
    ‖rho (d.gK t) (d.vK t)‖ ≤ d.tax t := by
  rw [H.tapped ht, vK, drift (H.rollsP.pos t ht), add_sub_right_comm, H.D_p ht, inject, rho_shift]
  exact ⟨by trop [H.pivot_rate ht, H.brake, (H.true.all .base ht).D], (H.pivot_rate ht).2⟩

lemma k_r (ht : t ∈ road) : (d.gK t).r = (d.gP t).r := by rw [H.tapped ht, r_shift]

lemma wind_dial : Dial d.X (fun t => phi (d.gK t) (d.vK t) * (d.gP t).r) := by
  refine Dial.of_deriv (H.rollsK.η_reg.ni.sub (.const _)) ?_
  intro t ht
  rw [← H.k_r ht, phi, div_mul_cancel₀ _ (H.rollsK.r_pos ht).ne']
  have b : HasDerivAt (fun s => (d.gK s).η) (d.vK t).η t := (H.rollsK.dot t ht).fst.snd
  exact b.sub_const _

lemma wind_sample (ht : t ∈ road) :
    ∃ s ∈ uIcc d.f t, d.X t = phi (d.gK s) (d.vK s) * (d.gP s).r * (t - d.f) := by
  simpa only [H.bullseye, sub_zero] using H.wind_dial.step H.f_mem ht

/-! ### Spin to the final tilt -/

lemma vanes (ht : t ∈ road) :
    U (d.gK t) d.tip.x = -d.h * (d.gP t).r * d.w t ∧
    Spin.V (d.gK t) d.tip.x = -d.h * (d.gP t).r := by
  constructor
  · change δ + -d.h * (d.gK t).η = _
    rw [w, X]
    field_simp [H.pivoted, (H.rollsP.r_pos ht).ne']
    ring
  · rw [Spin.V, H.k_r ht]
    rfl

lemma vane_bore (ht : t ∈ road) :
    bore (d.gK t) d.tip = (d.h * (d.gP t).r) ^ 2 * (1 + d.w t ^ 2) := by
  rw [bore, (H.vanes ht).1, (H.vanes ht).2]
  ring

lemma angle (ht : t ∈ road) :
    cos (d.gK t) d.tip = 1 - 2 / (1 + d.w t ^ 2) ∧
    sin (d.gK t) d.tip = 2 * d.w t / (1 + d.w t ^ 2) := by
  rw [cos, sin, (H.vanes ht).1, (H.vanes ht).2, H.vane_bore ht]
  constructor <;> field_simp [H.pivoted, (H.rollsP.r_pos ht).ne']
  ring

lemma angular (ht : t ∈ road) :
    ‖(phi (d.g₂ t) (d.v₂ t) - d.W t) + 2 * d.W t / (1 + d.w t ^ 2)‖ ≤ d.tax t ∧
    ‖rho (d.g₂ t) (d.v₂ t) + 2 * d.w t / (1 + d.w t ^ 2) * d.W t‖ ≤ d.tax t := by
  have c : 2 * d.W t / (1 + d.w t ^ 2) = d.W t - cos (d.gK t) d.tip * d.W t := by
    rw [(H.angle ht).1]; ring
  rw [H.unveiled ht, v₂, rotate_phi (H.rollsK.pos _ ht) d.tip_det,
    rotate_rho (H.rollsK.pos _ ht) d.tip_det, c, ← (H.angle ht).2]
  constructor
  · rw [← add_sub_assoc, sub_add_cancel, add_sub_right_comm, ← mul_sub]
    trop [H.kick_rate ht]
  · rw [sub_add, ← mul_sub]
    trop [H.kick_rate ht]

lemma length (ht : t ∈ road) :
    (d.g₂ t).r = 1 / (d.h ^ 2 * (d.gP t).r * (1 + d.w t ^ 2)) := by
  rw [H.unveiled ht, rotate_r (H.rollsK.pos t ht), H.vane_bore ht, H.k_r ht]
  field_simp [H.pivoted, (H.rollsP.r_pos ht).ne']

lemma k_eq (ht : t ∈ road) :
    d.k t = (d.gP d.f).r / ((d.gP t).r * (1 + d.w t ^ 2)) := by
  change (d.g₂ t).r / (d.h ^ 2 * (d.gP d.f).r)⁻¹ = _
  rw [H.length ht]
  field_simp [H.pivoted, (H.rollsP.r_pos ht).ne', (H.rollsP.r_pos H.f_mem).ne']

lemma reading (ht : t ∈ road) (late : gate ≤ t) :
    LateOK (d.state t) := by
  have tall := H.late_r ht late
  have k := after_gate late
  have w : ‖d.w t‖ ≤ spn 20 := by
    obtain ⟨s, hs, e⟩ := H.wind_sample ht
    have mem := subroad H.f_mem ht hs
    have gs : gate ≤ s := ordConnected_Ici.uIcc_subset H.f_gate late hs
    rw [w, e]
    trop [H.wind mem, H.kick_rate mem, H.budget mem, H.late_r mem gs, after_gate gs, tall,
      short_tour ht H.f_mem]
  have D : Band ‖(d.state t).D‖ (R t)⁻¹ (cap 351.1) := by
    change Band ‖(d.g₂ t).D‖ _ _
    rw [H.D_see ht]
    exact (H.true.all .base ht).D
  have r : Band ‖(d.state t).r‖ (‖B‖ ^ 2) (cap 728) := by
    change Band ‖(d.g₂ t).r‖ _ _
    rw [H.length ht]
    constructor <;> trop [tall, w, k, H.hinge, base_norm (d.w t)]
  exact ⟨H.rolls₂.pos _ ht, by trop [D], by trop [D, k], r.2, r.1, H.read_η ht late, H.read_clock ht⟩

lemma peak : d.focus.r = (d.state d.f).r := by
  change _ = (d.g₂ d.f).r
  rw [H.length H.f_mem, w, H.bullseye, zero_div, sq (0 : 𝓡), zero_mul, add_zero, mul_one, one_div]
  rfl

lemma focus : d.focus.OK := by
  have D : Band ‖d.focus.D‖ 1 (cap 600) := H.d_star
  have star := H.reading H.f_mem H.f_gate
  refine ⟨((H.true.moves α).pos _ H.f_mem).2, by trop [D], by trop [D], ?_, ?_, ?_, ?_⟩
  · rw [H.peak]; exact H.rolls₂.r_pos H.f_mem
  · rw [H.peak]; exact star.r_bound
  · rw [H.peak]; exact star.r_lo
  · change ‖d.L‖ ≤ _
    trop [H.power]

lemma k_pos (ht : t ∈ road) : 0 < d.k t :=
  div_pos (H.rolls₂.r_pos ht) H.focus.r_pos

/-! ### Short segments -/

variable {m : ℝ}

omit [HarmonicTransfer.FarApart] in
lemma stable_D (hs : s ∈ road) (ht : t ∈ road)
    (pos : 0 < m) (dur : m * ‖t - s‖ < 1) (fit : ∀ u ∈ uIcc s t, d.tax u ≤ m) :
    ‖(d.o.g α t).D‖ = ‖(d.o.g α s).D‖ ∧
    ‖(d.o.g α t).D - (d.o.g α s).D‖ ≤ m * ‖t - s‖ * ‖(d.o.g α s).D‖ := by
  refine H.true.D_dial.relative hs ht pos dur ?_
  intro u hu
  trop [fit u hu, pos, H.true.rates α (subroad hs ht hu)]

lemma stable (hs : s ∈ road) (ht : t ∈ road)
    (pos : 0 < m) (dur : m * ‖t - s‖ < 1) (fit : ∀ u ∈ uIcc s t, d.tax u ≤ m) :
    ‖(d.gP t).r‖ = ‖(d.gP s).r‖ ∧
    ‖(d.gP t).r - (d.gP s).r‖ ≤ m * ‖t - s‖ * ‖(d.gP s).r‖ := by
  refine H.rollsP.r_dial.relative hs ht pos dur ?_
  intro u hu
  trop [fit u hu, pos, H.pivot_rate (subroad hs ht hu)]

/-! ### On the peak -/

lemma steady (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ spn (-0.1)) :
    ‖d.W t - S‖ ≤ spn 0.91 ∧
    ‖(d.o.g α t).D - (d.o.g α d.f).D‖ ≤ spn (-0.09) * ‖(d.o.g α d.f).D‖ := by
  have e := H.stable_D H.f_mem ht (m := cap 351) (by tfast) (by trop [dur])
    (fun _ hu => H.budget (subroad H.f_mem ht hu))
  constructor
  · rw [W, ← sub_add_sub_cancel _ (d.L * (d.o.g α d.f).D), ← mul_sub]
    trop [e, H.tuned, dur, H.d_star, H.power]
  · trop [e, dur]

lemma track (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ spn (-0.1)) :
    ‖d.w t - ShearAmplifier.u d.f t‖ ≤ spn (-0.09) * ‖ShearAmplifier.u d.f t‖ := by
  obtain ⟨s, hs, e⟩ := H.wind_sample ht
  have mem := subroad H.f_mem ht hs
  have a := col_step hs
  have b := col_span (uIcc_subset_uIcc right_mem_uIcc hs)
  have clip := H.steady mem (a.trans dur)
  have slow : ‖phi (d.gK s) (d.vK s) - S‖ ≤ spn 0.91 := by
    rw [← sub_add_sub_cancel _ (d.W s)]
    trop [clip, H.kick_rate mem, H.budget mem]
  have steady := H.stable ht mem (m := cap 351) (by tfast) (by trop [b, dur])
    (fun _ hu => H.budget (subroad ht mem hu))
  rw [w, e, ShearAmplifier.u, div_sub' (H.rollsP.r_pos ht).ne']
  rw [← mul_assoc _ S, mul_comm _ S, ← sub_mul, drift_product]
  trop [slow, steady, b, dur]

lemma trail (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ spn (-0.1)) :
    ‖(1 + ShearAmplifier.u d.f t ^ 2) - (1 + d.w t ^ 2)‖ ≤ spn (-0.09) * ‖1 + d.w t ^ 2‖ := by
  rw [norm_sub_rev, add_sub_add_left_eq_sub, sq_sub_sq]
  trop [H.track ht dur, base_norm (d.w t)]

/-- Outside the central window, height is already turning the right way. -/
lemma sign (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ spn (-0.1))
    (low : spn (-0.5) ≤ ‖ShearAmplifier.u d.f t‖) :
    ShearAmplifier.u d.f t * rho (d.g₂ t) (d.v₂ t) ≤ 0 := by
  set x := ShearAmplifier.u d.f t with val
  have hi : ‖x‖ ≤ spn 0.9 := by rw [val, ShearAmplifier.u]; trop [dur]
  have near := H.track ht dur
  have aligned : 0 ≤ x * d.w t := by
    rw [show x * d.w t = x ^ 2 - -(x * (d.w t - x)) by ring]
    exact sub_nonneg.mpr (col_lt (sq_nonneg x) (by trop [near, low])).le
  let c := 2 * d.w t / (1 + d.w t ^ 2) * d.W t
  have major : 0 ≤ x * c := by
    rw [show x * c = (x * d.w t) * (2 / (1 + d.w t ^ 2) * d.W t) by unfold c; ring]
    exact mul_nonneg aligned (mul_nonneg (by positivity) (H.wind_pos ht).le)
  rw [← add_le_add_iff_left (x * c), add_comm _ (x * rho _ _), ← mul_add, add_zero]
  refine (col_lt major ?_).le
  unfold c
  trop [near, low, hi, H.angular ht, H.budget ht, H.steady ht dur, base_norm (d.w t)]

lemma pace (ht : t ∈ road) (dur : ‖t - d.f‖ ≤ spn (-0.1)) :
    |phi (d.g₂ t) (d.v₂ t) - d.W t| ≤ 100 * S / (1 + ShearAmplifier.u d.f t ^ 2) + sp 0.05 := by
  have err : |(phi (d.g₂ t) (d.v₂ t) - d.W t) + 2 * d.W t / (1 + d.w t ^ 2)| ≤ sp 0.05 :=
    (col_abs_lt (sp_pos _).le (by trop [H.angular ht, H.budget ht])).le
  rw [add_comm _ (sp 0.05), ← add_sub_cancel_right (phi _ _ - _) (2 * d.W t / (1 + d.w t ^ 2))]
  refine (abs_sub _ _).trans (add_le_add err ?_)
  have D : 0 < 1 + d.w t ^ 2 := by positivity
  rw [abs_of_pos (div_pos (mul_pos zero_lt_two (H.wind_pos ht)) D),
    div_le_div_iff₀ D (by positivity)]
  rw [← sub_le_sub_iff_right (2 * S * (1 + d.w t ^ 2)), ← sub_mul (100 * S), ← sub_mul 100,
    drift_product, ← mul_sub, show (100 : 𝓡) - 2 = 98 by norm_num]
  refine (col_lt (mul_nonneg (mul_nonneg (by norm_num) S_pos.le) D.le) ?_).le
  trop [H.steady ht dur, H.trail ht dur, base_norm (d.w t)]

lemma offset (ht : t ∈ road) :
    (d.state t).D * d.focus.L = d.W t := by
  change (d.g₂ t).D * d.L = _
  rw [H.D_see ht, W, mul_comm]

lemma near (ht : t ∈ road) (small : |ShearAmplifier.u d.f t| ≤ sp 0.9) :
    Near d.focus (d.state t) (ShearAmplifier.u d.f t) (rho (d.g₂ t) (d.v₂ t) * d.k t) (d.v₂ t).η := by
  have dur : ‖t - d.f‖ ≤ spn (-0.1) := by
    rw [ShearAmplifier.u] at small
    trop [norm_le_of_abs_le small]
  constructor
  · have pos := H.rollsP.r_pos ht
    have step := H.stable ht H.f_mem (m := cap 351) (by tfast)
      (by rw [norm_sub_rev]; trop [dur]) (fun _ hu => H.budget (subroad ht H.f_mem hu))
    rw [norm_sub_rev d.f] at step
    change ‖_ * d.k t - 1‖ ≤ _
    rw [H.k_eq ht, mul_div_assoc', div_sub_one (by positivity),
      mul_comm (d.gP t).r, drift_product]
    trop [step, dur, H.trail ht dur]
  · change ‖(d.g₂ t).D / (d.o.g α d.f).D - 1‖ ≤ _
    rw [H.D_see ht, div_sub_one (show (d.o.g α d.f).D ≠ 0 from H.focus.D_pos.ne')]
    trop [H.steady ht dur]
  · intro low
    rw [← mul_assoc]
    refine mul_nonpos_of_nonpos_of_nonneg (H.sign ht dur ?_) (H.k_pos ht).le
    trop [norm_mono (sp_pos _).le low]
  · rw [H.offset ht]
    exact H.pace ht dur

/-! ### Away from the peak -/

/-- A strong drift at t persists through to focus, with cheap enough loss
for *low-time* bounds even though it may be large. -/
lemma persistent (ht : t ∈ road) (fast : slow 207.8 ≤ ‖d.W t‖)
    (hs : s ∈ uIcc t d.f) : d.tax s < ‖d.W s‖ := by
  have mem := subroad ht H.f_mem hs
  rcases le_total (R s) (cap 600) with warm | high
  · trop [H.budget mem, H.wind mem, warm]
  have g : gate ≤ t := by
    by_contra! e
    trop [before_gate e.le, H.wind ht, fast]
  have deeper : R s ≤ R t := by
    rcases mem_uIcc.mp hs with i | i
    · exact tail (last_gate g) ((last_gate g).trans i.1) i.1
    · trop [after_dwell (H.f_wide.1.trans i.1), high]
  have cold : cap 500 ≤ R s := high.trans' (by tfast)
  unfold W at fast ⊢
  trop [fast, H.reserve mem (high.trans' (by tfast)), deeper, (H.true.deep .base mem cold).D,
    (H.true.deep .base ht (cold.trans deeper)).D]

lemma driving (ht : t ∈ road) (strong : d.tax t < ‖d.W t‖) :
    0 < phi (d.gK t) (d.vK t) ∧ ‖phi (d.gK t) (d.vK t)‖ = ‖d.W t‖ := by
  constructor
  · refine sub_lt_self_iff (d.W t) |>.mp (col_lt (H.wind_pos ht).le ?_)
    rw [norm_sub_rev]
    exact (H.kick_rate ht).1.trans_lt strong
  · trop [H.kick_rate ht, strong]

/-- If one can move some distance on a regime of cheaper errors,
penetration into the Lorentzian tail is at least distance × drift. -/
lemma separate (ht : t ∈ road) (fast : slow 207.8 ≤ ‖d.W t‖)
    (hs : s ∈ uIcc t d.f) (pos : 0 < m) (dur : m * ‖s - t‖ < 1)
    (fee : ∀ u ∈ uIcc t s, d.tax u ≤ m) :
    ‖d.W t‖ * ‖s - t‖ ≤ ‖d.w t‖ := by
  have whole := subroad ht H.f_mem
  have drive {u} (hu : u ∈ uIcc t d.f) :=
    H.driving (whole hu) (H.persistent ht fast hu)
  have i := uIcc_subset_uIcc left_mem_uIcc hs
  obtain ⟨u, hu, h⟩ := H.wind_dial.advance ht H.f_mem
    (fun _ h => mul_nonneg (drive h).1.le (H.rollsP.r_pos (whole h)).le) i
  have slice : ∀ v ∈ uIcc t u, d.tax v ≤ m := fun _ hv =>
    fee _ (uIcc_subset_uIcc left_mem_uIcc hu hv)
  have width : m * ‖u - t‖ < 1 := by trop [dur, pos, col_step hu]
  have mem := whole (i hu)
  rw [norm_mul, (drive (i hu)).2, W, H.bullseye] at h
  rw [W, w]
  trop [h, (H.stable ht mem pos width slice).1, (H.stable_D ht mem pos width slice).1,
    norm_pos_iff.mpr (H.rollsP.r_pos ht).ne']

/-- Trade drift against displacement: `W / sqrt (1+w²)` is cheap. -/
lemma off_track (ht : t ∈ road) (far : sp 0.9 ≤ |ShearAmplifier.u d.f t|) :
    ‖d.W t‖ ≤ max 1 ‖d.w t‖ * spn 0.101 := by
  rcases le_total (slow 207.8) ‖d.W t‖ with fast | cheap
  · obtain ⟨s, hs, width⟩ : ∃ s ∈ uIcc t d.f, ‖s - t‖ = ‖sp (-0.101)‖ := by
      rw [ShearAmplifier.u] at far
      refine inward_uIcc (by trop []) ?_
      rw [norm_sub_rev]
      trop [norm_mono (sp_pos _).le far]
    have edge := subroad ht (subroad ht H.f_mem hs)
    have sep := H.separate ht fast hs (m := cap 351) (by tfast)
      (by trop [width]) (fun _ hu => H.budget (edge hu))
    trop [sep, width]
  · trop [cheap]

lemma discounted (ht : t ∈ road) (pos : 0 < m)
    (far : ‖d.W t‖ ≤ max 1 ‖d.w t‖ * m) (cheap : d.tax t ≤ m) :
    ‖phi (d.g₂ t) (d.v₂ t) - d.W t‖ ≤ m ∧
    ‖rho (d.g₂ t) (d.v₂ t)‖ ≤ m := by
  constructor <;> trop [H.angular ht, far, pos, cheap, base_norm (d.w t)]

lemma far (ht : t ∈ road) (late : gate ≤ t) (off : sp 0.9 ≤ |ShearAmplifier.u d.f t|) :
    Far d.focus (d.state t) (rho (d.g₂ t) (d.v₂ t) * d.k t) (d.v₂ t).η := by
  have cost := H.off_track ht off
  have low := H.discounted ht (by tfast) cost (by trop [H.budget ht])
  have k : ‖d.k t‖ ≤ ‖sp (-1.74)‖ := by
    rw [H.k_eq ht]
    trop [H.wind ht, cost, H.late_r ht late, H.late_r H.f_mem H.f_gate, after_dwell H.f_wide.1,
      base_norm (d.w t)]
  refine ⟨k, by trop [low, k], ?_⟩
  rw [H.offset ht]
  exact low.1.trans (by tfast)

lemma profile {I} (sub : I ⊆ road) (after : I ⊆ Ici gate) :
    Profile d.focus d.state I := by
  refine ⟨H.focus, (H.rolls₂.reg.prod H.rolls₂.T_reg).ni.mono sub,
    fun _ ht => H.reading (sub ht) (after ht),
    fun _ ht => (H.rolls₂.T_dial.dot _ (sub ht)).hasDerivWithinAt, ?_⟩
  intro t ht
  have e : HasDerivAt (fun s => (d.g₂ s).η) (d.v₂ t).η t := (H.rolls₂.dot t (sub ht)).fst.snd
  refine ⟨_, _, ?_, e.hasDerivWithinAt, H.near (sub ht), H.far (sub ht) (after ht)⟩
  have g := (H.rolls₂.r_dot (sub ht)).div_const d.focus.r
  rw [mul_div_assoc] at g
  exact g.hasDerivWithinAt

/-! ### Early stability -/

/-- Flat rate through handoff. A strong drift needn't be cheap there,
so exploit the spin discount in either wing. -/
lemma low (ht : t ∈ road) (early : t ≤ hand 1) :
    ‖rho (d.g₂ t) (d.v₂ t)‖ ≤ slow 207.8 := by
  have spare : hand 1 + PressureLaw.margin ≤ hand 12 := by
    rw [hand_next]
    exact hand_mono (by norm_num)
  have m : t + PressureLaw.margin ≤ hand 12 := (add_le_add_left early _).trans spare
  have le : t ≤ t + PressureLaw.margin := le_add_of_nonneg_right PressureLaw.margin_pos.le
  have i : t + PressureLaw.margin ∈ uIcc t d.f := mem_uIcc.mpr (Or.inl ⟨le,
    m.trans ((hand_mono (by norm_num : (12 : 𝓡) ≤ 16)).trans H.time.1)⟩)
  have sub := subroad ht (subroad ht H.f_mem i)
  have tax {u} (hu : u ∈ uIcc t (t + PressureLaw.margin)) : d.tax u ≤ slow 208.5 :=
    H.reserve (sub hu) (high_floor (le_trans (by rw [uIcc_of_le le] at hu; exact hu.2) m))
  refine (H.discounted ht (by tfast) ?_ ((tax left_mem_uIcc).trans (by tfast))).2
  rcases le_total (slow 207.8) ‖d.W t‖ with fast | cheap
  · have lag := H.separate ht fast i (by tfast) (by rw [add_sub_cancel_left]; tfast)
      (fun _ hu => tax hu)
    rw [add_sub_cancel_left] at lag
    trop [lag]
  · trop [cheap]

omit H [HarmonicTransfer.FarApart] in
lemma covector {z : GramTriple} (v : z.Valid) {F : Sharp.Path} (steady : Steady F)
    {k : AsymptoticVector3} (x : k ⬝ᵥ z.x = 0) (ax : k ⬝ᵥ z.d = 0) (hs : s ∈ road) (ht : t ∈ road)
    (D : ‖(shapeOf F z t).D‖ = ‖(shapeOf F z s).D‖)
    (r : ‖(shapeOf F z t).r‖ = ‖(shapeOf F z s).r‖) :
    ‖(F t)⁻¹ᵀ *ᵥ k‖ = ‖(F s)⁻¹ᵀ *ᵥ k‖ := by
  have ky {u} (hu : u ∈ road) :
      ‖(F u)⁻¹ᵀ *ᵥ z.ky‖ ^ 2 = ‖(shapeOf F z u).D‖ / ‖(shapeOf F z u).r‖ := by
    have d : ‖(shapeOf F z u).D‖ = ‖(z.push (F u)).d‖ := norm_D _
    rw [← v.push_ky (steady.det u hu), (steady.valid v hu).norm_ky, norm_r, d, shapeOf, norm_Q]
    trop []
  have eq : ‖(F t)⁻¹ᵀ *ᵥ z.ky‖ = ‖(F s)⁻¹ᵀ *ᵥ z.ky‖ := by
    trop [ky ht, ky hs, D, r]
  rw [v.line x ax, Matrix.mulVec_smul, Matrix.mulVec_smul, norm_smul, norm_smul, eq]

lemma moon (hs : s ∈ road) (ht : t ∈ road) (early : s ≤ hand 1) (early' : t ≤ hand 1)
    (dur : ‖t - s‖ ≤ (slow 205)⁻¹) :
    ‖(d.F₁ t)⁻¹ᵀ *ᵥ mk3 d.o.e d.kick.slope‖ = ‖(d.F₁ s)⁻¹ᵀ *ᵥ mk3 d.o.e d.kick.slope‖ ∧
    ‖(d.F₂ 1 t)⁻¹ᵀ *ᵥ final d.o.e‖ = ‖(d.F₂ 1 s)⁻¹ᵀ *ᵥ final d.o.e‖ := by
  have i := subroad hs ht
  have sub : uIcc s t ⊆ Iic (hand 1) := ordConnected_Iic.uIcc_subset early early'
  have pos : 0 < slow 207.8 := by tfast
  have len : slow 207.8 * ‖t - s‖ < 1 := by trop [dur]
  have edge : hand 1 ≤ hand 12 := hand_mono (by norm_num)
  have fee : ∀ u ∈ uIcc s t, d.tax u ≤ slow 207.8 := fun _ hu =>
    (H.reserve (i hu) (high_floor (edge.trans' (sub hu)))).trans (by tfast)
  have D := (H.stable_D hs ht pos len fee).1
  constructor
  · have k := kick_axis H.true.unit H.licensed d.C
    refine covector H.full.valid H.hit₁.post k.kx k.kd hs ht ?_ (H.stable hs ht pos len fee).1
    rw [← gP, H.D_p ht, H.D_p hs]
    exact D
  · rw [← final_ky H.true.unit]
    refine covector (z := d.mount₂) (mount_valid H.true.unit α₂) H.full.post
      (GramTriple.ky_x _) (GramTriple.ky_d _) hs ht ?_ ?_
    · rw [← g₂, H.D_see ht, H.D_see hs]
      exact D
    · refine H.rolls₂.r_dial.flat hs ht pos len ?_
      intro u hu
      trop [H.low (i hu) (sub hu)]

end Law
end Fix

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
