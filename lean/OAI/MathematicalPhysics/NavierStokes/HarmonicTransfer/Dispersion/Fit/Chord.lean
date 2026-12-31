module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Elastic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Fit.Species
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Band-by-band mismatch notes

On a K line, summing the individual Cauchy responses gives the
bank response; there is one common factor (`gain`), very close to 1,
carrying the angular dependence.
-/

open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Dispersion.Fit

open Analysis.AsymptoticField Label Set Classical Frozen

section
variable [Scale]

def gain (l : Label) (ξ : 𝓡) : 𝓡 :=
  (ξ ^ 2 + (m l : 𝓡) ^ 2) / ω l ^ 2

/-- Conjugate for negative slope (reverses radiation side). -/
def shade (s : 𝓡) (z : 𝓒) : 𝓒 := if 0 < s then z else star z

lemma norm_shade (s z) : ‖shade s z‖ = ‖z‖ := by
  unfold shade; split
  · rfl
  · exact norm_star _

lemma sub_shade (s z t) : shade s z - shade s t = shade s (z - t) := by
  unfold shade; split
  · rfl
  · exact (star_sub ..).symm

variable [Capacity] {l : Label}

def slope (j : Slot) (w : 𝓡) := stretch j / w

def bias (j : Slot) := -(stretch j * center j)

/-- TX coordinate (slot's local coordinate applied to phase speed). -/
def arg (j : Slot) (w ξ : 𝓡) := slope j w * ξ + bias j

/-- Weight capturing TX decay away from a band's resonant interval. -/
def shadow (j : Slot) (w ξ : 𝓡) : ℝ :=
  (max 1 ‖arg j w ξ‖) ^ 2

lemma stretch_ne (j) : stretch j ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans (stretch_gt j))

lemma slope_ne {w} (hw : w ≠ 0) (j) : slope j w ≠ 0 :=
  div_ne_zero (stretch_ne j) hw

lemma slope_le (hl : isK l) (j) : ‖slope j (ω l)‖ ≤ ‖C‖ := by
  rw [slope]; trop [stretch_le j, hl.norm_ω]

lemma shadow_one (j w ξ) : 1 ≤ shadow j w ξ := one_le_pow₀ (le_max_left ..)

variable [Degree] [Palette]

/-- Slot contribution before gain. -/
def note (σ : Setting) (j : Slot) (w ξ : 𝓡) : 𝓒 :=
  strength j • shade (slope j w) (densityResponse (bump (turn σ j)) (arg j w ξ))

def chorus (σ : Setting) (s : Bank) (w ξ : 𝓡) : 𝓒 :=
  ∑ j ∈ pool s, note σ j w ξ

/-- Bank response, `Data.gamma`. -/
def voice (σ : Setting) (s : Bank) (l : Label) (ξ : 𝓡) : 𝓒 :=
  gain l ξ • chorus σ s (ω l) ξ

lemma note_neg (σ j) {w} (hw : w ≠ 0) (ξ) :
    note σ j (-w) (-ξ) = star (note σ j w ξ) := by
  have hs : slope j (-w) = -slope j w := div_neg _
  rw [note, note, arg, hs, neg_mul_neg, ← arg]
  rw [star_smul, star_trivial]
  rcases (slope_ne hw j).lt_or_gt with h | h
  · rw [shade, ite_eq_left (neg_pos.mpr h), shade, ite_eq_right h.not_gt, star_star]
  · rw [shade, ite_eq_right (neg_neg_of_pos h).not_gt, shade, ite_eq_left h]

lemma chorus_neg (σ s) {w} (hw : w ≠ 0) (ξ) :
    chorus σ s (-w) (-ξ) = star (chorus σ s w ξ) := by
  simp only [chorus, star_sum, note_neg σ _ hw]

lemma voice_neg (σ s) (hl : isK l) (ξ) :
    voice σ s (-l) (-ξ) = star (voice σ s l ξ) := by
  rw [voice, voice, map_neg, chorus_neg σ s (omega_ne hl), star_smul, star_trivial (gain l ξ),
      gain, gain, map_neg, map_neg, Int.cast_neg, neg_sq, neg_sq, neg_sq]

lemma chorus_core_same (σ τ w ξ) :
    chorus σ .core w ξ = chorus τ .core w ξ := by
  refine Finset.sum_congr rfl (fun j hj => ?_)
  obtain ⟨_, rfl⟩ := core_pool.mp hj
  rfl

variable {σ τ : Setting}

lemma regular_note (hσ : ‖σ‖ ≤ 1) (j w) : Regular (note σ j w) := by
  have hr := (regular_densityResponse (pin.small (turn_le hσ j)).rtest).after
    (show Regular (arg j w) from
    ((RegularOn.const _).mul .id).add (.const _))
  refine (RegularOn.const _).smul ?_
  unfold shade
  split
  · exact hr
  · exact hr.star

lemma regular_chorus (hσ : ‖σ‖ ≤ 1) (s w) : Regular (chorus σ s w) :=
  .sum fun _ _ => regular_note hσ _ _

lemma jet_note (hσ : ‖σ‖ ≤ 1) (hl : isK l) (j ξ) :
    JetBound zone (note σ j (ω l)) ξ 1 := by
  have hj : JetBound zone (fun x => densityResponse (bump (turn σ j)) (arg j (ω l) x)) ξ 1 := by
    simp only [arg, add_comm _ (bias _)]
    apply ((pin.small (turn_le hσ j)).jetNorm_densityResponse _).comp_affine_one
    intro v hv
    change ‖v‖ ≤ _ at hv
    change ‖_‖ ≤ _
    trop [hv, slope_le hl j]
  refine (JetBound.const_of (strength_le _)).smul_one_left ?_
  unfold shade
  split
  · exact hj
  · exact hj.star

lemma jet_chorus (hσ : ‖σ‖ ≤ 1) (hl : isK l) (s ξ) :
    JetBound zone (chorus σ s (ω l)) ξ 1 :=
  JetBound.sum zero_le_one fun j _ => jet_note hσ hl j ξ

lemma note_decay (hσ : ‖σ‖ ≤ 1) (j w ξ) :
    ‖note σ j w ξ‖ ≤ ‖strength j‖ / shadow j w ξ := by
  have hj := turn_le hσ j
  rw [note, norm_smul, norm_shade]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (cjet_densityResponse (pin.reg hj) (pin.short hj) (pin.cjet hj) _).norm (norm_nonneg _)

lemma note_le (hσ : ‖σ‖ ≤ 1) (j w ξ) :
    ‖note σ j w ξ‖ ≤ ‖strength j‖ :=
  (note_decay hσ j w ξ).trans (div_le_self (norm_nonneg _) (shadow_one ..))

omit [Capacity] in
lemma tx_sub_decay {r s} (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) (u) :
    ‖densityResponse (bump r) u - densityResponse (bump s) u‖ ≤ ‖r - s‖ / (max 1 ‖u‖)^2 := by
  rw [← Pi.sub_apply, ← densityResponse_sub (pin.small hr).rtest (pin.small hs).rtest]
  refine (cjet_densityResponse ((pin.reg hr).sub (pin.reg hs)) ?_ (pin.cjet_sub hr hs) u).norm
  intro x hx
  dsimp only
  rw [pin.short hr hx, pin.short hs hx, sub_self]

omit [Capacity] in
lemma tx_sub {r s} (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) (u) :
    ‖densityResponse (bump r) u - densityResponse (bump s) u‖ ≤ ‖r - s‖ :=
  (tx_sub_decay hr hs u).trans (div_le_self (norm_nonneg _) (one_le_pow₀ (le_max_left ..)))

lemma note_sub_decay (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (j w ξ) :
    ‖note σ j w ξ - note τ j w ξ‖ ≤ ‖σ - τ‖ / shadow j w ξ := by
  rw [note, note, ← smul_sub, sub_shade, norm_smul, norm_shade]
  refine (mul_le_of_le_one_left (norm_nonneg _) (strength_le _)).trans ?_
  refine (tx_sub_decay (turn_le hσ j) (turn_le hτ j) _).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  cases j with
  | wave i => exact norm_le_pi_norm (σ - τ) i
  | _ => simp [turn]

lemma chorus_sub (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (s w ξ) :
    ‖chorus σ s w ξ - chorus τ s w ξ‖ ≤ ‖σ - τ‖ := by
  rw [chorus, chorus, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ =>
    (note_sub_decay hσ hτ j w ξ).trans (div_le_self (norm_nonneg _) (shadow_one ..))

lemma chorus_core (hσ : ‖σ‖ ≤ 1) (w ξ) :
    ‖chorus σ .core w ξ‖ ≤ ‖D‖⁻¹ ^ 50 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by tfast) fun j hj => ?_
  obtain ⟨_, rfl⟩ := core_pool.mp hj
  exact (note_le hσ ..).trans (by rw [strength]; tfast)

/-! ## Recover the transform definition -/

lemma lane_recip (σ j w) :
    recipDensity w (lane σ j) =
      (amp j / |w|) • fun x => bump (turn σ j) (arg j w x) := by
  funext x
  simp only [recipDensity, lane, knob, inv_div, arg, slope, bias, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, ← mul_div_assoc (stretch _), mul_div_right_comm (stretch _) x w, sub_eq_add_neg,
      mul_div_right_comm]

lemma test_lane (hσ : ‖σ‖ ≤ 1) (j) {w} (hw : w ≠ 0) :
    RTest (recipDensity w (lane σ j)) := by
  rw [lane_recip]
  exact rtest_smul (rtest_affine (pin.small (turn_le hσ j)).rtest (slope_ne hw j) _) _

omit [Degree] [Palette] in
private lemma pressure_amp (j l ξ) :
    pressureFactor l ξ * (amp j / |ω l|) * |slope j (ω l)| = gain l ξ * strength j := by
  rw [pressureFactor, amp, slope, gain, abs_div, ← sq_abs (ω l)]
  have hK : K ≠ 0 := by tfast
  have hs := abs_ne_zero.mpr (stretch_ne j)
  field_simp

lemma tx_lane (hσ : ‖σ‖ ≤ 1) (hl : isK l) (j ξ) :
    pressureFactor l ξ • densityResponse (recipDensity (ω l) (lane σ j)) ξ =
      gain l ξ • note σ j (ω l) ξ := by
  have ht := (pin.small (turn_le hσ j)).rtest
  have hs := slope_ne (omega_ne hl) j
  rw [lane_recip]
  unfold arg
  rw [densityResponse_smul (rtest_affine ht hs _),
    Pi.smul_apply, densityResponse_affine ht hs, ← smul_assoc,
      ← smul_assoc, smul_eq_mul, smul_eq_mul, pressure_amp, mul_smul]
  rfl

lemma voice_eq (hσ : ‖σ‖ ≤ 1) (hl : isK l) (s ξ) :
    voice σ s l ξ = pressureFactor l ξ *
      densityResponse (recipDensity (ω l) (density σ (pool s))) ξ := by
  rw [show recipDensity (ω l) (density σ (pool s)) =
    ∑ j ∈ pool s, recipDensity (ω l) (lane σ j) from funext fun _ => by
      simp only [Finset.sum_apply, recipDensity, density, div_eq_mul_inv, Finset.sum_mul]]
  rw [voice, chorus, ← Algebra.smul_def,
    densityResponse_sum (fun j _ => test_lane hσ j (omega_ne hl)),
      Finset.sum_apply, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => (tx_lane hσ hl j ξ).symm)

end

/-!
## The mismatch symbol

Assemble the voices with impedance and elasticity. The leading part
is simply the constant vacuum plus all the spin notes (at unit gain).
On a broad band, control jets and the Lipschitz constant of
the lower-order remainder in the speed-profile parameters.
-/

section
variable [Scale] {l l' : Label} {ξ : 𝓡}

lemma sub_one_smul (a : 𝓡) (z : 𝓒) : (a - 1) • z = a • z - z := by rw [sub_smul, one_smul]

def flex (ξ : 𝓡) (z : 𝓒) : 𝓒 :=
  z * (transfer (loadFactor ξ * z) - 1)

section
variable [Capacity] [Degree] [Palette]

/-- Normalized mismatch symbol of the full linear frozen model. -/
def pitch (σ : Setting) (l : Label) (ξ : 𝓡) : 𝓒 :=
  impA l ξ + voice σ .core l ξ +
    voice σ .spin l ξ * transfer (loadFactor ξ * voice σ .spin l ξ)

lemma pitch_flex (σ l ξ) : pitch σ l ξ =
    impA l ξ + voice σ .core l ξ + voice σ .spin l ξ + flex ξ (voice σ .spin l ξ) := by
  rw [pitch, flex, mul_sub, mul_one, add_assoc _ (voice σ .spin l ξ), add_sub_cancel]

end

lemma regular_gain (l) : Regular (gain l) := by
  unfold gain
  simp only [div_eq_mul_inv]
  exact ((RegularOn.id.pow _).add (.const _)).mul (.const _)

lemma id_band (hl : isK l) (h : ξ ∈ band l) : JetBound zone (fun x => x) ξ ‖K‖ :=
  JetBound.id (band_norm hl h).le fun v hv => le_trans hv (by tfast)

lemma jet_gain (hl : isK l) (h : ξ ∈ band l) : JetBound zone (gain l) ξ 1 := by
  unfold gain
  simp only [div_eq_mul_inv]
  refine ((((id_band hl h).pow _).add (.const _)).mul (.const _)).mono ?_
  rw [max_eq_left (by trop)]
  trop [hl.norm_ω]

lemma gain_sub (hl : isK l) (h : ξ ∈ band l) :
    ‖gain l ξ - 1‖ ≤ ‖D‖⁻¹ ^ 10 := by
  rw [gain, div_sub_one (pow_ne_zero _ (omega_ne hl)), add_sub_right_comm, sq_sub_sq]
  trop [hl.norm_ω, band_omega h]

lemma gain_norm (hl : isK l) (h : ξ ∈ band l) : ‖gain l ξ‖ = 1 := by trop [gain_sub hl h]

lemma regular_wall (l) : Regular (impA l) :=
  RegularOn.add (.const _) (.mul (.const _) .id)

lemma jet_wall (hl : isK l) (h : ξ ∈ band l) : JetBound zone (impA l) ξ 1 := by
  refine ((JetBound.const _).add ((JetBound.const _).mul (id_band hl h))).mono (max_le ?_ ?_)
  · trop [norm_impC l]
  · trop [norm_impS l]

lemma wall_close (hl : isK l) (h : ξ ∈ band l) :
    ‖(impA l ξ : 𝓒) - vacuum l‖ ≤ ‖D‖⁻¹ ^ 10 := by
  rw [← map_sub, norm_algebraMap']
  exact (close_impA hl (band_omega h)).trans (by tfast)

local notation "small" => (‖D‖⁻¹ ^ 10)

lemma regular_load : Regular (fun ξ => (loadFactor ξ : 𝓒)) := by
  unfold loadFactor
  simp only [div_eq_mul_inv]
  exact ((RegularOn.const _).mul ((RegularOn.id.mul (.const _)).pow _)).neg.ofReal

lemma jet_load (hl : isK l) (h : ξ ∈ band l) :
    JetBound zone (fun ξ => (loadFactor ξ : 𝓒)) ξ small := by
  unfold loadFactor
  simp only [div_eq_mul_inv]
  exact ((JetBound.const _).mul (((id_band hl h).mul (.const _)).pow _)).neg.ofReal.mono (by tfast)

lemma load_le (hl : isK l) (h : ξ ∈ band l) : ‖(loadFactor ξ : 𝓒)‖ ≤ small :=
  (jet_load hl h).norm

lemma transfer_small {z} (hz : ‖z‖ ≤ 1) (hw : ‖(loadFactor ξ : 𝓒)‖ ≤ small) :
    ‖transfer (loadFactor ξ * z) - 1‖ ≤ small :=
  (transfer_close (by trop [hw, hz])).trans (by trop [hw, hz])

lemma flex_le {z} (hz : ‖z‖ ≤ 1) (hw : ‖(loadFactor ξ : 𝓒)‖ ≤ small) :
    ‖flex ξ z‖ ≤ small := by rw [flex]; trop [hz, transfer_small hz hw]

lemma flex_sub {z w} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖(loadFactor ξ : 𝓒)‖ ≤ small) :
    ‖flex ξ z - flex ξ w‖ ≤ small * ‖z - w‖ := by
  let f := fun z => transfer (loadFactor ξ * z) - 1
  have hz' : ‖f z‖ ≤ small := transfer_small hz hx
  have hsub : ‖f z - f w‖ ≤ ‖(loadFactor ξ : 𝓒)‖ * ‖z - w‖ := by
    rw [show f z - f w = transfer (loadFactor ξ * z) - transfer (loadFactor ξ * w) from
      sub_sub_sub_cancel_right _ _ _, ← norm_mul, mul_sub]
    exact transfer_lip (by trop [hz, hx]) (by trop [hw, hx])
  change ‖z * f z - w * f w‖ ≤ _
  rw [← sub_add_sub_cancel _ (w * f z), ← sub_mul, ← mul_sub]
  trop [hz', hsub, hx, hw]

lemma gain_same (e : tl l = tl l') (m' : |m l| = |m l'|) : gain l = gain l' := by
  have he : (m l : 𝓡)^2 = (m l' : 𝓡)^2 := by
    have : m l ^ 2 = m l' ^ 2 := by rw [← sq_abs (m l), m', sq_abs]
    rw [← Int.cast_pow, this, Int.cast_pow]
  unfold gain
  rw [ω_eq.mpr e, he]

variable [Capacity] [Degree] [Palette] {σ τ : Setting}

lemma voice_core_same (σ τ l ξ) : voice σ .core l ξ = voice τ .core l ξ := by
  rw [voice, voice, chorus_core_same σ τ]

lemma pitch_same (σ) (e : tl l = tl l') (m' : |m l| = |m l'|) : pitch σ l = pitch σ l' := by
  unfold pitch voice
  rw [ω_eq.mpr e, gain_same e m', impA_same e m']

lemma pitch_neg (σ) (hl : isK l) (ξ) :
    pitch σ (-l) (-ξ) = star (pitch σ l ξ) := by
  have el : loadFactor (-ξ) = loadFactor ξ := by rw [loadFactor, loadFactor, neg_div, neg_sq]
  rw [pitch, pitch, impA_neg, el, voice_neg σ _ hl, voice_neg σ _ hl,
      star_add, star_add, star_mul', ← transfer_star, star_mul']
  rw [star_ofReal, star_ofReal]

lemma jet_voice (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (s) :
    JetBound zone (voice σ s l) ξ 1 :=
  (jet_gain hl h).smul_one_left (jet_chorus hσ hl s ξ)

lemma voice_le (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (s) :
    ‖voice σ s l ξ‖ ≤ 1 :=
  (jet_voice hσ hl h s).norm

lemma voice_core (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    ‖voice σ .core l ξ‖ ≤ small := by
  rw [voice, norm_smul, gain_norm hl h, one_mul]
  exact (chorus_core hσ ..).trans (by tfast)

lemma regular_voice (hσ : ‖σ‖ ≤ 1) (s l) : Regular (voice σ s l) :=
  (regular_gain _).smul (regular_chorus hσ _ _)

lemma jet_input (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    JetBound zone (fun ξ => loadFactor ξ * voice σ .spin l ξ) ξ small :=
  ((jet_load hl h).mul (jet_voice hσ hl h _)).mono (mul_one _).le

lemma jet_pitch (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    JetBound zone (pitch σ l) ξ 1 := by
  have hj := jet_input hσ hl h
  have ht := (transfer_regularOn_cjet (r := small) (by tfast) (by tfast)).2 _ hj.norm
  refine ((jet_wall hl h).ofReal.add_same (jet_voice hσ hl h _)).add_same
    (((jet_voice hσ hl h _).mul ?_).mono (one_mul 1).le)
  exact ht.comp_ball (f := fun y => loadFactor y * voice σ .spin l y) hj

lemma reg_pitch (hσ : ‖σ‖ ≤ 1) (hl : isK l) :
    RegularOn (pitch σ l) (band l) := by
  have hv (s) := (regular_voice hσ s l).mono (subset_univ (band l))
  exact (((regular_wall l).mono (subset_univ _)).ofReal.add (hv _)).add
    ((hv _).mul ((transfer_regularOn_cjet (r := small) (by tfast) (by tfast)).1.comp
      ((regular_load.mono (subset_univ _)).mul (hv _)) fun _ h => (jet_input hσ hl h).norm))

lemma pitch_outer (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    ‖pitch σ l ξ - vacuum l - voice σ .spin l ξ‖ ≤ small := by
  rw [pitch_flex, sub_right_comm, add_sub_right_comm, add_sub_cancel_right,
      add_sub_right_comm, add_sub_right_comm]
  trop [wall_close hl h, voice_core hσ hl h, flex_le (voice_le hσ hl h .spin) (load_le hl h)]

lemma pitch_close (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    ‖pitch σ l ξ - (vacuum l + chorus σ .spin (ω l) ξ)‖ ≤ small := by
  rw [← sub_sub]
  refine um_trans (pitch_outer hσ hl h) ?_
  rw [voice, ← sub_one_smul]
  trop [gain_sub hl h, (jet_chorus hσ hl .spin ξ).norm]

lemma pitch_sub_voice (σ τ l ξ) :
    pitch σ l ξ - pitch τ l ξ =
    (voice σ .spin l ξ - voice τ .spin l ξ) +
      (flex ξ (voice σ .spin l ξ) - flex ξ (voice τ .spin l ξ)) := by
  rw [pitch_flex, pitch_flex, voice_core_same σ τ, add_sub_add_comm, add_sub_add_left_eq_sub]

lemma pitch_sub (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) :
    ‖(pitch σ l ξ - pitch τ l ξ) -
      (chorus σ .spin (ω l) ξ - chorus τ .spin (ω l) ξ)‖ ≤ small * ‖σ - τ‖ := by
  have hf := flex_sub (voice_le hσ hl h .spin) (voice_le hτ hl h .spin) (load_le hl h)
  rw [pitch_sub_voice, add_sub_right_comm]
  refine um_add ?_ (hf.trans ?_)
  · rw [voice, voice, ← smul_sub, ← sub_one_smul]
    trop [gain_sub hl h, chorus_sub hσ hτ .spin (ω l) ξ]
  · rw [voice, voice, ← smul_sub, norm_smul, gain_norm hl h, one_mul]
    exact mul_le_mul_of_nonneg_left (chorus_sub hσ hτ ..) (by tfast)

end

/-!
## Isolation of spinning notes

In a broad band, a single spinning note can affect leading order.
It requires alignment of the leading temporal label, so the
vacuum term corresponds to a harmonic. For actual cancellation,
the harmonic must be fundamental; alignment also at plate
precision then forces the full temporal label.
-/

section
variable [Capacity] {l : Label} {i j : trios.Yoke}

/-- K coefficient vector proportional to that of the spinning line:
its charge is then the proportionality factor. -/
def Aligned (l : Label) (i : trios.Yoke) : Prop :=
  idx l = charge l • idx (trios.primary i)

lemma Aligned.charged (ha : Aligned l i) (hl : isK l) : charge l ≠ 0 :=
  fun e => hl (by rw [show (tl l).1 = idx l from rfl, ha, e, zero_smul])

lemma Aligned.unique (ha : Aligned l i) (hb : Aligned l j) (hl : isK l) : i = j := by
  have he : idx (trios.primary i) = idx (trios.primary j) :=
    smul_right_injective _ (ha.charged hl) (ha.symm.trans hb)
  exact Subtype.ext (trios.line_injective (Prod.ext he rfl))

lemma aligned_tl (e : tl l = tl (entry i)) : Aligned l i := by
  change (tl l).1 = TL.charge (tl l) • (trios.line i).1
  rw [e, entry]
  split
  · rw [trios.tl_primary, trios.charge_line, one_smul]
  · rw [map_neg, map_neg, trios.tl_primary, trios.charge_line, neg_smul, one_smul]; rfl

variable [Scale]

def phase (i : trios.Yoke) : 𝓡 := (center (.wave i))⁻¹

lemma phase_unit (i) : ‖phase i‖ = 1 := by rw [phase, norm_inv, center_norm, inv_one]

lemma phase_speed (i) : k (trios.primary i.val) * phase i = ω (trios.primary i) := by
  have he : k (entry i) * phase i = ω (entry i) := by
    rw [phase, center, inv_div, mul_div_cancel₀]
    exact norm_pos_iff.mp (by rw [(entryK _).norm_k]; tfast)
  unfold entry at he
  split at he
  · exact he
  rwa [map_neg, map_neg, neg_mul, neg_inj] at he

lemma phase_arg {ξ : 𝓡} (hl : isK l) (i) :
    ‖arg (.wave i) (ω l) ξ‖ = ‖C‖ * ‖ξ * phase i - ω l‖ := by
  let j := Slot.wave i
  have he : arg j (ω l) ξ = slope j (ω l) * (ξ - center j * ω l) := by
    rw [arg, bias, mul_sub, slope, mul_comm (center j), ← mul_assoc, div_mul_cancel₀ _ (omega_ne hl)]
    rfl
  rw [he, show ξ - center j * ω l = center j * (ξ * phase i - ω l) from by
    rw [mul_sub, mul_left_comm (center j) ξ, phase,
      mul_inv_cancel₀ (ne_of_unit (center_norm j)), mul_one],
      norm_mul, slope, norm_div, norm_mul, center_norm, one_mul, hl.norm_ω, stretch_wave]
  congr 1; tfast

lemma phase_near (hl : isK l) {ξ} (h : ξ ∈ band l) {r : ℝ} (hr : margin < r)
    (hi : ‖arg (.wave i) (ω l) ξ‖ ≤ r) : ‖k l * phase i - ω l‖ < r := by
  rw [phase_arg hl] at hi
  rw [← sub_add_sub_cancel _ (ξ * phase i), ← sub_mul]
  have he := band_k.mp h
  rw [norm_sub_rev] at he
  trop [hi, he, hr, margin_pos, phase_unit i]

omit [Scale] [Capacity] in
private lemma normalize {M : Type} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    {u v : M} {a b : ℤ} (q : M →+ ℤ) (hv : q v = 1)
    (ha : a ≠ 0) (h : a • u = b • v) :
    u = q u • v := by
  have hc := congrArg q h
  rw [map_zsmul, map_zsmul, hv, smul_eq_mul, smul_eq_mul, mul_one] at hc
  rw [← hc, mul_smul] at h
  exact smul_right_injective M ha h

lemma aligned_of_near (hl : isK l) (hi : ‖k l * phase i - ω l‖ < ‖D‖) : Aligned l i := by
  obtain ⟨a, b, ha, -, he⟩ := proportional_idx hl (trios.active_primary i).isK hi (by
    rw [phase_speed, sub_self, norm_zero]; tfast)
  let q : KLabel →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id _
  exact normalize q (trios.charge_primary i) ha he

lemma tl_of_near (hl : isK l) (hi : ‖k l * phase i - ω l‖ < ‖kd‖) :
    tl l = charge l • trios.line i := by
  obtain ⟨a, b, ha, -, he⟩ :=
    proportional_tl hl.not_low (trios.active_primary i).isK.not_low hi (by
      rw [phase_speed, sub_self, norm_zero]; tfast)
  rw [low, map_sub, map_zsmul, map_zsmul, trios.tl_primary, sub_eq_zero] at he
  exact normalize TL.charge (trios.charge_line i) ha he

lemma shadow_unaligned (hl : isK l) {ξ} (h : ξ ∈ band l) (ha : ¬ Aligned l i) :
    ‖D‖^2 ≤ shadow (.wave i) (ω l) ξ := by
  refine pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_right (le_of_not_gt fun hi => ?_)) _
  exact ha (aligned_of_near hl (phase_near hl h (by tfast) hi.le))

omit [Scale] in
lemma Aligned.a_eq (ha : Aligned l i) :
    |a l| = ((charge l).natAbs : ℝ) * speed i := by
  have he := congrArg TL.alphabet.a ha
  rw [map_zsmul, zsmul_eq_mul] at he
  change a l = _ at he
  rw [he, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  rfl

lemma Aligned.vacuum_eq (ha : Aligned l i) :
    vacuum l = weight i * ((charge l).natAbs : 𝓡)⁻¹ := by
  rw [vacuum, ha.a_eq, mul_inv_rev, fixed_mul, fixed_inv ((charge l).natAbs : ℝ), fixed_natCast]
  rfl

lemma vacuum_entry (e : tl l = tl (entry i)) : vacuum l = weight i := by
  change fixed ((|TL.a (tl l)|)⁻¹) = _
  rw [e, entry]
  split
  · rfl
  · rw [map_neg, map_neg, abs_neg]; rfl

lemma slope_entry (i) : slope (.wave i) (ω (entry i)) = C :=
  mul_div_cancel_right₀ _ (omega_ne (entryK i))

lemma arg_entry (i ξ) :
    arg (.wave i) (ω (entry i)) ξ = C * (ξ - k (entry i)) := by
  rw [arg, slope_entry, bias, stretch, center, mul_assoc,
    mul_div_cancel₀ _ (omega_ne (entryK i)), mul_sub]
  rfl

variable [Degree] [Palette]

lemma note_entry (σ ξ) (e : tl l = tl (entry i)) :
    note σ (.wave i) (ω l) ξ =
    weight i • densityResponse (bump (σ i)) (C * (ξ - k (entry i))) := by
  rw [ω_eq.mpr e, note, arg_entry, slope_entry, shade, ite_eq_left (by tfast)]
  rfl

local notation "tiny" => (‖D‖⁻¹ ^ 2)

omit [Degree] [Palette] in
private lemma except (i : trios.Yoke) (f : Slot → 𝓒) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, i ≠ j → ‖f (.wave j)‖ ≤ r) :
    ‖(∑ j ∈ pool .spin, f j) - f (.wave i)‖ ≤ r := by
  rw [← Finset.sum_erase_eq_sub (h := spin_pool.mpr ⟨i, rfl⟩)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun j hj => ?_
  obtain ⟨hn, hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨j, rfl⟩ := spin_pool.mp hj
  exact h j (mt (congrArg Slot.wave) hn.symm)

variable {σ τ : Setting} {ξ : 𝓡}

lemma note_tiny (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (ha : ¬ Aligned l i) :
    ‖note σ (.wave i) (ω l) ξ‖ ≤ tiny :=
  (note_decay hσ ..).trans (by trop [strength_le (.wave i), shadow_unaligned hl h ha])

lemma chorus_tiny (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (ha : ∀ i, ¬ Aligned l i) :
    ‖chorus σ .spin (ω l) ξ‖ ≤ tiny := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by tfast) fun j hj => ?_
  obtain ⟨i, rfl⟩ := spin_pool.mp hj
  exact note_tiny hσ hl h (ha i)

lemma neutral (hσ : ‖σ‖ ≤ 1) (hl : isK l) (hc : charge l = 0) (h : ξ ∈ band l) :
    ‖voice σ .spin l ξ‖ ≤ tiny := by
  rw [voice, norm_smul, gain_norm hl h, one_mul]
  exact chorus_tiny hσ hl h fun _ ha => ha.charged hl hc

lemma chorus_aligned (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (ha : Aligned l i) :
    ‖chorus σ .spin (ω l) ξ - note σ (.wave i) (ω l) ξ‖ ≤ tiny :=
  except i _ (by tfast) fun _ hn => note_tiny hσ hl h fun hb => hn (ha.unique hb hl)

lemma chorus_aligned_sub (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (hl : isK l)
    (h : ξ ∈ band l) (ha : Aligned l i) :
    ‖(chorus σ .spin (ω l) ξ - chorus τ .spin (ω l) ξ)
      - (note σ (.wave i) (ω l) ξ - note τ (.wave i) (ω l) ξ)‖ ≤ tiny * ‖σ - τ‖ := by
  rw [chorus, chorus, ← Finset.sum_sub_distrib]
  refine except i _ (mul_nonneg (by tfast) (norm_nonneg _)) fun j hn => ?_
  have hs := shadow_unaligned hl h fun hb => hn (ha.unique hb hl)
  exact (note_sub_decay hσ hτ ..).trans (by trop [hs])

lemma pitch_aligned (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (ha : Aligned l i) :
    ‖pitch σ l ξ - (vacuum l + note σ (.wave i) (ω l) ξ)‖ ≤ tiny := by
  refine um_trans ((pitch_close hσ hl h).trans (by tfast)) ?_
  rw [add_sub_add_left_eq_sub]
  exact chorus_aligned hσ hl h ha

lemma pitch_entry (hσ : ‖σ‖ ≤ 1) (hl : isK l) (h : ξ ∈ band l) (e : tl l = tl (entry i)) :
    ‖pitch σ l ξ -
      weight i • (1 + densityResponse (bump (σ i)) (C * (ξ - k (entry i))))‖ ≤ tiny := by
  have hh := pitch_aligned hσ hl h (aligned_tl e)
  rw [vacuum_entry e, note_entry _ _ e] at hh
  rwa [smul_add, Algebra.smul_def, mul_one]

lemma pitch_entry_sub (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ ≤ 1)
    (i : trios.Yoke) (h : ξ ∈ band (entry i)) :
    ‖(pitch σ (entry i) ξ - pitch τ (entry i) ξ) -
      weight i • (densityResponse (bump (σ i)) (C * (ξ - k (entry i))) -
        densityResponse (bump (τ i)) (C * (ξ - k (entry i))))‖ ≤ tiny * ‖σ - τ‖ := by
  rw [smul_sub, ← note_entry _ _ rfl, ← note_entry _ _ rfl]
  exact um_trans
    ((pitch_sub hσ hτ (entryK i) h).trans (by trop))
    (chorus_aligned_sub hσ hτ (entryK i) h (aligned_tl rfl))

/-! ## Necessary conditions for cancellation -/

lemma argument_small (hσ : ‖σ‖ ≤ 1) {w} (hu : ‖note σ (.wave i) w ξ‖ = 1) :
    ‖arg (.wave i) w ξ‖ ≤ 1 := by
  have hh := note_decay hσ (.wave i) w ξ
  rw [hu, strength, norm_weight, shadow] at hh
  have hm := le_max_left 1 ‖arg (.wave i) w ξ‖
  have hn := le_max_right 1 ‖arg (.wave i) w ξ‖
  trop [hh, hm, hn]

omit [Capacity] [Degree] [Palette] in
lemma norm_shade_add_nat (s z) (n : ℕ) :
    ‖(n : 𝓒)⁻¹ + shade s z‖ = ‖(n : 𝓒)⁻¹ + z‖ := by
  unfold shade; split
  · rfl
  · rw [← norm_star (_ + z), star_add, star_inv₀, star_natCast]

lemma fundamental (hσ : ‖σ‖ ≤ 1) (hs : ‖σ i - home‖ < 1) (ha : Aligned l i) (hl : isK l)
    (h : ξ ∈ band l) (he : ‖pitch σ l ξ‖ < 1) :
    (charge l).natAbs = 1 ∧ ‖arg (.wave i) (ω l) ξ‖ < 1 := by
  have hv : ‖(vacuum l : 𝓒)‖ = 1 := by rw [norm_algebraMap', norm_vacuum hl]
  have hh : ‖vacuum l + note σ (.wave i) (ω l) ξ‖ < 1 := by
    trop [he, pitch_aligned hσ hl h ha]
  have hi : ‖note σ (.wave i) (ω l) ξ‖ = 1 := by trop [hv, hh]
  rw [ha.vacuum_eq, map_mul, map_inv₀, map_natCast, ← Algebra.smul_def, note, strength, turn,
      ← smul_add, norm_smul, norm_weight, one_mul, norm_shade_add_nat] at hh
  have hk : ‖((charge l).natAbs : 𝓒)⁻¹ + densityResponse (bump home)
    (arg (.wave i) (ω l) ξ)‖ < 1 := by
    rw [← add_sub_cancel _ (densityResponse (bump home) _), ← add_assoc]
    apply um_add_lt hh
    rw [norm_sub_rev]
    exact (tx_sub ((norm_le_pi_norm σ i).trans hσ) home_le _).trans_lt hs
  have hm : ¬ 2 ≤ (charge l).natAbs := fun hn => hk.ne (pin.bounds.higher hn _)
  have hn : (charge l).natAbs = 1 := by have := ha.charged hl; omega
  rw [hn, Nat.cast_one, inv_one] at hk
  exact ⟨hn, (argument_small hσ hi).lt_of_ne (fun e => hk.ne (pin.bounds.off e))⟩

lemma critical_if_small (hσ : ‖σ‖ ≤ 1) (hs : ∀ i, ‖σ i - home‖ < 1) (hl : isK l)
    (h : ξ ∈ band l) (he : ‖pitch σ l ξ‖ < 1) : trios.Critical l := by
  have hv : ‖(vacuum l : 𝓒)‖ = 1 := by rw [norm_algebraMap', norm_vacuum hl]
  obtain ⟨i, ha⟩ : ∃ i, Aligned l i := by
    by_contra! hn
    trop [pitch_close hσ hl h, chorus_tiny hσ hl h hn, he, hv]
  obtain ⟨hn, hu⟩ := fundamental hσ (hs i) ha hl h he
  have ht := tl_of_near hl (phase_near hl h (by tfast) (hu.le.trans (by tfast)))
  refine ⟨i, i.2, ?_⟩
  rw [ht]
  rcases show charge l = 1 ∨ charge l = -1 from by omega with e | e
  · left; rw [e, one_smul]
  · right; rw [e, neg_smul, one_smul]

lemma center_if_small (hσ : ‖σ‖ ≤ 1) (hs : ∀ i, ‖σ i - home‖ < 1) (hl : isK l)
    (h : ξ ∈ band l) (he : ‖pitch σ l ξ‖ < 1) (e : tl l = tl (entry i)) :
    ‖C * (ξ - k (entry i))‖ < 1 := by
  rw [← arg_entry, ← ω_eq.mpr e]
  exact (fundamental hσ (hs i) (aligned_tl e) hl h he).2

end

end HarmonicTransfer.Dispersion.Fit

end

end OAI.MathematicalPhysics.NavierStokes
