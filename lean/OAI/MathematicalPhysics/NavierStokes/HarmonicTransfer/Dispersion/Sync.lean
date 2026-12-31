module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Elastic
import OAI.Analysis.AsymptoticField.CauchyTransform.PrescribedZero
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Fit.ResonanceTuning
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The fitted population and dispersion symbol

Given tuning, we finish the proof of estimates: angular splitting,
denominator sizes, synchronization of the wave spectrum.
See `buildFit` at the end, installing this solution.

## Angular splitting and multiplier lower bounds

At the spinning frequency the wall angular coefficient gives
exactly half the vacuum times the angular gain coefficient.
Here's why modes separate: in the critical region the bulk
angular shift is minus twice this wall shift (up to smaller
terms), and their net effect is independent of softness.
Even where its size competes with the tuned pitch, they can't
cancel because the latter shows in the imaginary part.

Combining this with the noncollision analysis we locate every
small denominator. Its size formula then gives relative jet
bounds by interpolation.
-/

open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Dispersion.Fit

open Analysis.AsymptoticField Label Set Classical Frozen

section
variable [Scale]

/-- If jets are bounded and values small, jets are small too. -/
lemma localJet {f : 𝓡 → 𝓒} {s : Set 𝓡} {b r : ℝ} {x : 𝓡} (hr : 0 < r)
    (hf : RegularOn f s) (hs : IsOpen s)
    (hd : ∀ y : 𝓡, ‖y - x‖ < r → y ∈ s)
    (hb : ∀ y : 𝓡, ‖y - x‖ < r → JetBound {v | ‖v‖ ≤ r} f y b)
    {a} (ha : ∀ y : 𝓡, ‖y - x‖ < r → ‖f y‖ ≤ a) :
    JetBound {v | ‖v‖ ≤ r} f x a := by
  simp only [← dist_eq_norm_sub, ← Metric.mem_ball] at hd hb ha
  exact hf.interp hs (fun _ => hd _) (JetThick.ball x r).step hb ha x (Metric.mem_ball_self hr)

end

section
variable [Scale] {l : Label}

local notation "splitCost" => (‖K‖⁻¹ ^ 2)

def gainGap (l l' : Label) : 𝓡 :=
  ((m l : 𝓡)^2 - (m l' : 𝓡)^2) / ω l ^ 2

def wallGap (l l' : Label) : 𝓡 :=
  gainGap l l' * vacuum l / 2

lemma gain_gap {l'} (e : tl l = tl l') (ξ) :
    gain l ξ - gain l' ξ = gainGap l l' := by
  rw [gain, gain, gainGap, ← ω_eq.mpr e, ← sub_div, add_sub_add_left_eq_sub]

lemma wall_gap {l'} (e : tl l = tl l') (ξ) :
    impA l ξ - impA l' ξ = wallGap l l' :=
  impA_angle e ξ

lemma wallGap_norm {l'} (hl : isK l) (hne : |m l| ≠ |m l'|) :
    ‖wallGap l l'‖ = splitCost := by
  have hm : m l ^ 2 ≠ m l' ^ 2 := by rwa [← sq_abs, ← sq_abs (m l'),
    Ne, sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)]
  rw [wallGap, gainGap, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_sub, norm_div, norm_mul, norm_div,
    norm_intCast_col (sub_ne_zero.mpr hm)]
  trop [hl.norm_ω, norm_vacuum hl]

variable [Capacity] {i : trios.Yoke} {ξ : 𝓡}

def u (i : trios.Yoke) (ξ : 𝓡) : 𝓡 := C * (ξ - k (entry i))

variable [Degree] [Palette]

lemma voice_sub (σ s) (e : tl l = tl (entry i)) (ξ) :
    voice σ s l ξ - voice σ s (entry i) ξ =
      gainGap l (entry i) • chorus σ s (ω (entry i)) ξ := by
  rw [voice, voice, ω_eq.mpr e, ← sub_smul, gain_gap e]

variable {σ : Setting}

/-- If pitch at the oriented entry is small, change of pitch with angular mode
is minus change of vacuum impedance, to leading order: after assembling terms,
the needed cancellation is `vacuum + chorus` small on the spin bank. -/
lemma pitch_diff (hσ : ‖σ‖ ≤ 1)
    (hl : isK l) (e : tl l = tl (entry i)) (h : ξ ∈ band l)
    (hp : ‖pitch σ (entry i) ξ‖ < 1)
    {r : ℝ} (hr : 0 < r) (ha : ‖wallGap l (entry i)‖ ≤ r) :
    ‖pitch σ l ξ - pitch σ (entry i) ξ + wallGap l (entry i)‖ < r := by
  have he := entryK i
  have h' := h
  rw [band_tl e] at h'
  rw [wallGap] at ha
  have hg : ‖gainGap l (entry i)‖ ≤ r := by trop [ha, norm_vacuum hl]
  have hspin : ‖vacuum (entry i) + chorus σ .spin (ω (entry i)) ξ‖ < 1 := by
    trop [pitch_close hσ he h', hp]
  have hv : ‖voice σ .spin l ξ - voice σ .spin (entry i) ξ‖ ≤ r := by
    rw [voice_sub _ _ e]
    trop [hg, (jet_chorus hσ he .spin ξ).norm]
  have hf := flex_sub (voice_le hσ hl h .spin) (voice_le hσ he h' .spin) (load_le hl h)
  rw [pitch_flex, pitch_flex, add_sub_add_comm, add_right_comm, add_sub_add_comm,
      add_sub_add_comm, ← map_sub, wall_gap e, voice_sub _ _ e, voice_sub _ _ e]
  have shuffle (a b c : 𝓒) : a + b + c + a = (a + a + c) + b := by
    rw [add_right_comm a b, add_right_comm (a + c), add_right_comm a c]
  rw [shuffle, ← map_add, wallGap, add_halves, vacuum_eq e, map_mul, ← Algebra.smul_def, ← smul_add]
  trop [hr, hf, hv, hg, hspin, chorus_core hσ (ω (entry i)) ξ]

namespace Tuned

variable (hs : Tuned σ)
include hs

lemma error (hu : ‖u i ξ‖ ≤ 1) :
    ‖pitch σ (entry i) ξ - target i (u i ξ)‖ ≤ ‖u i ξ‖ * defect * ‖soft i (u i ξ)‖ := by
  have hm := hs.fit i hu
  rw [miss, show probe i (u i ξ) = ξ from probe_at _ _, pow_succ, mul_assoc,
    norm_smul, norm_inv, norm_weight, inv_one, one_mul] at hm
  rw [mul_comm, norm_soft]
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _) (mul_nonneg (norm_nonneg _) defect_pos.le))

lemma error_lt (hu : ‖u i ξ‖ ≤ 1) :
    ‖pitch σ (entry i) ξ - target i (u i ξ)‖ < ‖soft i (u i ξ)‖ := by
  have hn := norm_pos_iff.mpr (soft_pos i (u i ξ)).ne'
  trop [hs.error hu, defect_lt, hu, hn]

lemma norm_entry (hu : ‖u i ξ‖ ≤ 1) :
    ‖pitch σ (entry i) ξ‖ = ‖soft i (u i ξ)‖ :=
  um_eq (target_norm i hu) (hs.error_lt hu)

lemma center_im (hu : ‖u i ξ‖ < 1) :
    ‖cim (pitch σ (entry i) ξ)‖ = ‖pitch σ (entry i) ξ‖ := by
  have he := (norm_cim_le _).trans_lt (hs.error_lt hu.le)
  rw [cim.map_sub] at he
  rw [hs.norm_entry hu.le]
  exact um_eq (target_im i hu) he

lemma center_lt (hu : ‖u i ξ‖ < 1) : ‖pitch σ (entry i) ξ‖ < 1 := by
  rw [hs.norm_entry hu.le, norm_soft]
  exact pow_lt_one₀ (le_max_of_le_right (norm_nonneg _))
    (max_lt (by tfast) hu) (by have := orderN_lower; omega)

omit hs [Capacity] [Degree] [Palette] in
private lemma norm_shift {p z : 𝓒} {a : 𝓡} (hi : ‖cim z‖ = ‖z‖)
    (he : ‖p - z + a‖ < max ‖z‖ ‖a‖) : ‖p‖ = max ‖z‖ ‖a‖ := by
  have hn := norm_cim_le (z - a)
  rw [cim.map_sub, cim_ofReal, sub_zero, hi] at hn
  rw [sub_add] at he
  rcases le_total ‖z‖ ‖a‖ with h | h
  · rw [max_eq_right h] at he ⊢; trop [h, he, hn]
  · rw [max_eq_left h] at he ⊢; trop [h, he, hn]

lemma norm_center (hl : isK l) (e : tl l = tl (entry i)) (h : ξ ∈ band l)
    (hu : ‖u i ξ‖ < 1) :
    ‖pitch σ l ξ‖ = max ‖soft i (u i ξ)‖ ‖wallGap l (entry i)‖ := by
  rw [← hs.norm_entry hu.le]
  refine norm_shift (hs.center_im hu)
    (pitch_diff hs.norm hl e h (hs.center_lt hu) ?_ (le_max_right ..))
  rw [hs.norm_entry hu.le]
  exact lt_max_of_lt_left (norm_pos_iff.mpr (soft_pos ..).ne')

/-- No other small denominators; local max control to use for interpolation. -/
structure Safe (σ : Setting) (l : Label) (ξ : 𝓡) : Prop where
  lower : ‖delta‖ ≤ ‖pitch σ l ξ‖
  unselected : ¬ trios.Selected l → splitCost ≤ ‖pitch σ l ξ‖
  narrow : ‖ξ - k l‖ ≤ ‖rho‖ → ¬ trios.Resonant l → ‖pitch σ l ξ‖ = 1
  shift (η) : ‖η - ξ‖ < ‖X‖⁻¹ → ‖pitch σ l η‖ ≤ ‖pitch σ l ξ‖

omit hs [Degree] [Palette] in
private lemma center_narrow (hu : ‖u i ξ‖ < 1) (hk : ‖ξ - k l‖ ≤ ‖rho‖) : l = entry i := by
  by_contra hn
  have hf := one_le_norm_k (sub_ne_zero.mpr hn)
  rw [map_sub, ← sub_add_sub_cancel _ ξ] at hf
  rw [norm_sub_rev] at hk
  unfold u at hu
  trop [hf, hk, hu]

omit hs [Palette] in
private lemma shift_cost (hu : ‖u i ξ‖ < 1) {η} (hη : ‖η - ξ‖ ≤ ‖X‖⁻¹) :
    ‖u i η‖ < 1 ∧ ‖soft i (u i η)‖ = ‖soft i (u i ξ)‖ := by
  have hh : ‖u i η - u i ξ‖ ≤ ‖C/X‖ := by
    rw [u, u, ← mul_sub, sub_sub_sub_cancel_right]
    trop [hη]
  refine ⟨by trop [hu, hh], ?_⟩
  rw [norm_soft, norm_soft, max_comm, um_max_eq hh, max_comm]

omit hs [Capacity] [Degree] [Palette] in
private lemma shift_band (h : ξ ∈ band l) {η} (hη : ‖η - ξ‖ < ‖X‖⁻¹) : η ∈ band l :=
  um_trans (hη.le.trans (by tfast)) h

lemma safe_entered (hl : isK l) (e : tl l = tl (entry i)) (h : ξ ∈ band l)
    (hsmall : ‖pitch σ l ξ‖ < 1) : Safe σ l ξ := by
  have hu : ‖u i ξ‖ < 1 := center_if_small hs.norm hs.close hl h hsmall e
  have hn := hs.norm_center hl e h hu
  constructor
  · rw [hn, norm_soft, ← Degree.ratio, norm_pow]
    exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _)
  · intro hne
    rw [hn, wallGap_norm hl]
    · exact le_max_right ..
    intro hm
    refine hne ⟨i, i.2, ?_⟩
    rw [e, hm, entry]
    split
    · exact ⟨Or.inl rfl, rfl⟩
    · rw [map_neg, map_neg, abs_neg]; exact ⟨Or.inr rfl, rfl⟩
  · intro hk hne
    refine (hne ?_).elim
    rw [center_narrow hu hk, entry]
    split
    · exact ⟨i, i.2, Or.inl rfl⟩
    · exact ⟨i, i.2, Or.inr rfl⟩
  · intro η hη
    obtain ⟨hm, hc⟩ := shift_cost hu hη.le
    rw [hn, hs.norm_center hl e (shift_band h hη) hm, hc]

lemma upper (hl : isK l) (h : ξ ∈ band l) : ‖pitch σ l ξ‖ ≤ 1 :=
  (jet_pitch hs.norm hl h).norm

lemma safe (hl : isK l) (h : ξ ∈ band l) : Safe σ l ξ := by
  rcases (hs.upper hl h).eq_or_lt with hh | hsmall
  · constructor
    · rw [hh]; tfast
    · intro; rw [hh]; tfast
    · intros; exact hh
    · intro η hη; rw [hh]; exact hs.upper hl (shift_band h hη)
  obtain ⟨i, hi, he⟩ := critical_if_small hs.norm hs.close hl h hsmall
  have ho : tl l = tl (entry i) ∨ tl (-l) = tl (entry i) := by
    rw [map_neg, entry]
    split
    · exact he.imp_right fun e => by rw [e, neg_neg]; rfl
    · rw [map_neg]
      exact he.symm.imp_right (congrArg Neg.neg)
  let j : trios.Yoke := ⟨i, hi⟩
  rcases ho with e | e
  · exact hs.safe_entered (i := j) hl e h hsmall
  have ne (η) : ‖pitch σ (-l) (-η)‖ = ‖pitch σ l η‖ := by rw [pitch_neg σ hl, norm_star]
  have hn := hs.safe_entered (i := j) (isK_neg.mpr hl) e (band_neg.mpr h) (by rwa [ne])
  constructor
  · rw [← ne]; exact hn.lower
  · rw [← ne]; exact fun h => hn.unselected (by rwa [FrequencyGraph.selected_neg])
  · intro hk hr
    rw [← ne]
    exact hn.narrow (by rwa [map_neg, neg_sub_neg, norm_sub_rev])
      (by rwa [FrequencyGraph.resonant_neg])
  · intro η hη
    rw [← ne η, ← ne ξ]
    exact hn.shift _ (by rwa [neg_sub_neg, norm_sub_rev])

lemma regular (hl : isK l) (h : ξ ∈ band l) (hn : ¬ trios.Critical l) :
    ‖pitch σ l ξ‖ = 1 :=
  le_antisymm (hs.upper hl h) (le_of_not_gt
    (mt (critical_if_small hs.norm hs.close hl h) hn))

lemma jet (hl : isK l) (h : ξ ∈ band l) :
    JetBound {v | ‖v‖ ≤ ‖X‖⁻¹} (pitch σ l) ξ ‖pitch σ l ξ‖ :=
  localJet (by tfast) (reg_pitch hs.norm hl) (band_clopen _).isOpen (fun _ => shift_band h)
    (fun _ hη => (jet_pitch hs.norm hl (shift_band h hη)).mono_ball (by tfast)) (hs.safe hl h).shift

end Tuned

end

/-!
## Synchronization of the soft spectral profile

When we divide a windowed version of the wing by the pitch,
the fit gives (up to diagonal and scale factors) very nearly the
model Lorentzian power. We check this in physical orientation,
and check also a real-part lower bound useful to show strict
extraction. Jet control follows by interpolation.
-/

variable [Scale] {q r : 𝓡}

lemma scale_eq (hr : ‖r - q‖ < scale q) : scale r = scale q := by
  refine le_antisymm (scale_le hr.le) ?_
  by_contra! hn
  exact lt_irrefl (scale q) (max_lt ((le_max_left ..).trans_lt hn)
    (um_pass_lt (um_symm_lt hr) ((le_max_right ..).trans_lt hn)))

lemma zone_of_four (hq : |C*q| ≤ 4) : q ∈ zone := by
  rw [mem_zone, ← norm_abs_eq_norm]
  exact (norm_mono (abs_nonneg _) hq).trans (by trop)

lemma nearby_four (hq : |C*q| ≤ 3) (hr : ‖r - q‖ < scale q) : |C*r| ≤ 4 := by
  have hd := scale_zone (zone_of_four (hq.trans (by norm_num)))
  have he : |C*r - C*q| < 1 :=
    col_abs_lt zero_le_one (by rw [← mul_sub]; trop [hr, hd])
  rw [← sub_add_cancel (C*r) (C*q)]
  exact (abs_add_le ..).trans ((add_le_add he.le hq).trans (by norm_num))

variable [Degree]

def fall (q : 𝓡) : ℝ := max 1 ‖X*q‖ ^ orderN

lemma fall_one (q) : 1 ≤ fall q := one_le_pow₀ (le_max_left ..)
lemma fall_pos (q) : 0 < fall q := one_pos.trans_le (fall_one q)

lemma fall_eq (hr : ‖r - q‖ < scale q) : fall r = fall q := by
  rw [fall, fall, ← scale_norm, ← scale_norm, scale_eq hr]

lemma delta_fall (q) : ‖delta‖ * fall q = max ‖C/X‖ ‖C*q‖ ^ orderN := by
  rw [fall, ← Degree.ratio, norm_pow, orderN, ← mul_pow, mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_one, ← norm_mul, ← mul_assoc, div_mul_cancel₀ _ (by tfast)]

lemma fall_zone (hq : q ∈ zone) : fall q ≤ ‖delta‖⁻¹ := by
  rw [← one_div, le_div_iff₀' (by tfast), delta_fall]
  exact pow_le_one₀ (le_max_of_le_right (norm_nonneg _)) (max_le (by tfast) (mem_zone.mp hq))

lemma fall_neg (q) : fall (-q) = fall q := by rw [fall, fall, mul_neg, norm_neg]

variable [Palette]

def traceWing (q : 𝓡) : 𝓒 :=
  ccut 8 (C*q) • wing (C*q)

lemma trace_zero : traceWing 0 = 1 := by
  rw [traceWing, mul_zero, ccut_eq_one (by positivity) (by norm_num), one_smul, wing_zero]

lemma trace_short (hq : q ∉ zone) : traceWing q = 0 := by
  rw [mem_zone, not_le] at hq
  rw [traceWing, ccut_eq_zero_of_lt (by positivity) (by trop [hq]), zero_smul]

lemma regular_trace : Regular traceWing :=
  ((regular_ccut _).smul regular_wing).after ((RegularOn.const C).mul .id)

lemma jet_trace (q) : JetBound zone traceWing q 1 :=
  ((cjet_ccut_of_le (by positivity) (by simp) _).smul_one_left (jet_wing _)).comp_linear
    (C • ContinuousLinearMap.id 𝓡 𝓡) (fun _ => mem_zone.mp)

variable [Capacity]

/-- Windowed wing (or conjugate reflection) for `Data.hat`. -/
def antenna (i : trios.Idx) : 𝓡 → 𝓒 :=
  if i.2 = 0 then traceWing else fun q => star (traceWing (-q))

lemma regular_antenna (i) : Regular (antenna i) := by
  unfold antenna; split
  · exact regular_trace
  · exact (regular_trace.after RegularOn.id.neg).star

lemma jet_antenna (i q) : JetBound zone (antenna i) q 1 := by
  unfold antenna; split
  · exact jet_trace _
  · exact ((jet_trace _).comp_linear (-ContinuousLinearMap.id 𝓡 𝓡)
      (fun _ => neg_zone.mpr)).star

lemma antenna_zero (i) : antenna i 0 = 1 := by
  unfold antenna; split
  · exact trace_zero
  · dsimp only; rw [neg_zero, trace_zero, star_one]

lemma antenna_short (i) (hq : q ∉ zone) : antenna i q = 0 := by
  unfold antenna; split
  · exact trace_short hq
  · dsimp only; rw [trace_short (q := -q) (by rwa [neg_zone]), star_zero]

lemma antenna_star {i j} (h : trios.Adj i j) (q) : star (antenna i q) = antenna j (-q) := by
  unfold antenna
  split
  · rw [ite_eq_right (h.index.mp ‹_›), neg_neg]
  · rw [ite_eq_left (not_not.mp (mt h.index.mpr ‹_›)), star_star]

/-- Pitch control at a spinning offset, packaged to transfer from oriented to actual
sign. `residual` is synchronization before dividing by the pitch. -/
structure Status (i : trios.Yoke) (q : 𝓡) (p signal : 𝓒) : Prop where
  norm (hq : q ∈ zone) : ‖p‖ = ‖delta‖ * fall q
  re (hq : q ∈ zone) : - (1/100 : 𝓡) ≤ cre p
  far (hq : q ∉ zone) (hm : ‖q‖ ≤ margin) : ‖p‖ = 1
  residual (hq : |C*q| ≤ 4) :
    ‖delta • signal - profile i q • p‖ ≤ ‖delta‖ * (‖C*q‖ * defect)

omit [Palette] in
lemma Status.flip {i p signal} (h : Status i (-q) p signal) :
    Status i q (star p) (star signal) := by
  constructor
  · intro hq
    rw [norm_star, h.norm (neg_zone.mpr hq), fall_neg]
  · intro hq
    rw [cre_star]; exact h.re (neg_zone.mpr hq)
  · intro hq hm
    rw [norm_star]
    exact h.far (mt neg_zone.mp hq) (by rwa [norm_neg])
  · intro hq
    have hh := h.residual (by rwa [mul_neg, abs_neg])
    rw [mul_neg, norm_neg, profile, mul_neg, quad, neg_sq, ← quad, ← profile] at hh
    rwa [← norm_star, star_sub, star_smul, star_smul, star_star, star_star,
        star_trivial delta, star_trivial (profile _ _)]

omit [Degree] [Palette] in
lemma weight_range (i) : weight i ∈ Icc 0 1 := by
  constructor
  · rw [weight, ← fixed_zero, fixed_le]; exact inv_nonneg.mpr (speed_pos i).le
  · rw [weight, ← fixed_one, fixed_le]; exact inv_le_one_of_one_le₀ (trios.abs_a i).1.le

lemma nominal_re (i) (u) :
    - (1/1000 : 𝓡) ≤ cre (weight i • (1 + densityResponse (bump home) u)) := by
  rw [cre.map_smul, smul_eq_mul, cre.map_add, cre_one]
  have h : -1.001 ≤ cre (densityResponse (bump home) u) := pin.bounds.lower u
  have h' : - (1/1000 : 𝓡) ≤ 1 + cre (densityResponse (bump home) u) :=
    le_trans (by norm_num : - (1/1000 : 𝓡) ≤ 1 + -1.001) (add_le_add le_rfl h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (weight_range i).1)
  rw [mul_neg, neg_le_neg_iff]
  exact mul_le_of_le_one_left (by positivity) (weight_range i).2

omit [Capacity] [Degree] [Palette] in
private lemma re_transfer {p z : 𝓒} (h : -(1/1000 : 𝓡) ≤ cre z) (he : ‖p-z‖ < 1) :
    -(1/100 : 𝓡) ≤ cre p := by
  have hn := (norm_cre_le _).trans_lt he
  rw [cre.map_sub] at hn
  have h' : |cre p - cre z| < (1/1000 : 𝓡) :=
    col_abs_lt (by positivity) (by trop [hn])
  rw [← sub_add_cancel (cre p) (cre z)]
  exact le_trans (by norm_num) (add_le_add (abs_lt.mp h').1.le h)

/-- Primary (physical, not oriented) pitch at offset `q`. -/
def actual (σ : Setting) (i : trios.Yoke) (q : 𝓡) :=
  pitch σ (trios.primary i) (k (trios.primary i) + q)

def synced (σ : Setting) (i : trios.Yoke) (q : 𝓡) :=
  trios.diag i * antenna i q * (delta / actual σ i q)

namespace Tuned

variable {σ : Setting} (hs : Tuned σ)
include hs

lemma status_entry (i q) :
    Status i q (pitch σ (entry i) (k (entry i) + q)) (oriented i * traceWing q) := by
  have ue : u i (k (entry i) + q) = C*q := by rw [u, add_sub_cancel_left]
  have hu (h : q ∈ zone) : ‖u i (k (entry i) + q)‖ ≤ 1 := ue.symm ▸ mem_zone.mp h
  constructor
  · intro hq
    rw [hs.norm_entry (hu hq), ue, norm_soft, delta_fall]
  · intro hq
    exact re_transfer (nominal_re ..)
      (um_trans_lt ((hs.error_lt (hu hq)).trans_le (soft_le i (hu hq)))
        ((target_error i (hu hq)).trans_lt defect_lt))
  · intro hq hm
    have he := entryK i
    have hb := (band_k_add (l := entry i)).mpr hm
    refine le_antisymm (hs.upper he hb) (le_of_not_gt fun h' => hq ?_)
    have hc := center_if_small hs.norm hs.close he hb h' rfl
    exact mem_zone.mpr (ue ▸ hc.le)
  · intro hq
    have he := hs.error (hu (zone_of_four hq))
    rw [ue] at he
    have hn : ‖profile i q‖ * ‖soft i (C*q)‖ = ‖delta‖ := by
      rw [← norm_mul, profile_soft, norm_mul, norm_heightAt, mul_one]
    rw [traceWing, ccut_eq_one (by positivity) (hq.trans (by norm_num)), one_smul,
      ← profile_target, ← smul_sub, norm_smul, norm_sub_rev]
    trop [he, hn]

lemma status (i q) : Status i q (actual σ i q) (trios.diag i * antenna i q) := by
  unfold antenna actual
  split
  · rename_i h
    have he := hs.status_entry i q
    rw [entry, ite_eq_left h, oriented, ite_eq_left h] at he
    exact he
  · rename_i h
    have he := (hs.status_entry i (-q)).flip
    rw [entry, ite_eq_right h, oriented, ite_eq_right h, map_neg, ← neg_add,
        pitch_neg σ (trios.active_primary i).isK, star_star, star_mul', star_star] at he
    exact he

lemma norm_actual (i) (hq : q ∈ zone) : ‖actual σ i q‖ = ‖delta‖ * fall q :=
  (hs.status i q).norm hq

lemma actual_ne (i) (hq : q ∈ zone) : actual σ i q ≠ 0 :=
  norm_pos_iff.mp (by rw [hs.norm_actual i hq]; exact mul_pos (by tfast) (fall_pos q))

lemma reg_actual (i) : RegularOn (actual σ i) zone :=
  (reg_pitch hs.norm (trios.active_primary i).isK).comp ((RegularOn.const _).add .id)
    (fun _ h => band_k_add.mpr (zone_margin h))

lemma jet_actual (i) (hq : q ∈ zone) :
    JetBound (dirs q) (actual σ i) q ‖actual σ i q‖ := by
  have hd (y) (hy : ‖y - q‖ < scale q) := nearby_zone hq hy.le
  refine localJet (scale_pos _) (hs.reg_actual i) zone_open hd (b := 1) ?_ ?_
  · intro y hy
    have hj := jet_pitch hs.norm (trios.active_primary i).isK (band_k_add.mpr (zone_margin (hd y hy)))
    exact hj.comp_affine _ (ContinuousLinearMap.id 𝓡 𝓡) (fun _ hv => dirs_zone hq hv)
  · intro y hy
    rw [hs.norm_actual i (hd y hy), hs.norm_actual i hq, fall_eq hy]

lemma reg_synced (i) : RegularOn (synced σ i) zone :=
  ((RegularOn.const _).mul ((regular_antenna _).mono (subset_univ _))).mul
    ((RegularOn.const _).div (hs.reg_actual _) (fun _ => hs.actual_ne i))

lemma jet_synced (i) (hq : q ∈ zone) :
    JetBound (dirs q) (synced σ i) q (fall q)⁻¹ := by
  refine (((JetBound.const _).mul ((jet_antenna _ _).mono_set (dirs_zone hq))).mul
    ((JetBound.const _).div (hs.jet_actual _ hq) (hs.actual_ne i hq) le_rfl)).mono ?_
  rw [norm_algebraMap', hs.norm_actual i hq, trios.norm_diag, one_mul, one_mul, ← div_div,
      div_self (by tfast), one_div]

lemma sync_error (i) (hq : |C*q| ≤ 4) :
    ‖synced σ i q - profile i q‖ ≤ ‖C*q‖ * defect / fall q := by
  have hz := zone_of_four hq
  rw [synced, ← mul_div_assoc, mul_comm _ (algebraMap _ 𝓒 delta),
      div_sub' (hs.actual_ne i hz), mul_comm (actual σ i q), norm_div, hs.norm_actual i hz,
      ← Algebra.smul_def, ← Algebra.smul_def]
  trop [(hs.status i q).residual hq, fall_pos q]

lemma jet_error (i) (hq : |C*q| ≤ 3) :
    JetBound (dirs q) (fun v => synced σ i v - profile i v) q (defect / fall q) := by
  have hd (y) (hy : ‖y - q‖ < scale q) := zone_of_four (nearby_four hq hy)
  have hf := (hs.reg_synced i).sub (((regular_profile i).mono (subset_univ _)).ofReal)
  refine localJet (scale_pos _) hf zone_open hd (b := (fall q)⁻¹) ?_ ?_
  · intro y hy
    rw [← fall_eq hy, ← scale_eq hy]
    exact (hs.jet_synced i (hd y hy)).sub_same (jet_profile i y).ofReal
  · intro y hy
    rw [← fall_eq hy]
    exact (hs.sync_error i (nearby_four hq hy)).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left defect_pos.le (mem_zone.mp (hd y hy)))
        (fall_pos _).le)

end Tuned
end HarmonicTransfer.Dispersion.Fit

/-! ## Installation -/

namespace HarmonicTransfer.Dispersion

open Analysis.AsymptoticField

section
open Fit Classical Frozen
variable [Scale] [Capacity] [Degree] [Palette]

abbrev install (σ : Setting) : Data where
  gamma := voice σ
  symb := pitch σ
  hat := antenna
  d := halfN
  height := heightAt
  breadth := radius

variable {σ : Setting}

private lemma shapeOf (hs : Tuned σ) (i : trios.Yoke) :
    letI := install σ; Shape i := by
  let := install σ
  exact {
    breadth_pos := radius_pos i
    norm_breadth := norm_radius i
    mass := mass_profile i
    norm_model := norm_profile i
    regular_model := regular_profile i
    jet_model := jet_profile i
    regular_hat := regular_antenna i
    jet_hat := jet_antenna i
    hat_zero := antenna_zero i
    short_hat := antenna_short i
    norm_crit := hs.norm_actual i
    reg_crit := hs.reg_actual i
    jet_crit := hs.jet_actual i
    cre_crit := (hs.status i _).re
    error _ h := hs.sync_error i (h.trans (by norm_num))
    jet_error _ := hs.jet_error i
    unit_far := (hs.status i _).far
  }

private lemma lawOf (hs : Tuned σ) :
    letI := install σ; Law := by
  let := install σ
  exact {
    bounds hl := {
      forward_jet := jet_pitch hs.norm hl
      reg := reg_pitch hs.norm hl
      lower h := (hs.safe hl h).lower
      jet := hs.jet hl
      regular := hs.regular hl
      unselected h := (hs.safe hl h).unselected
      narrow h := (hs.safe hl (band_k.mpr (zone_margin h))).narrow h
      gamma_bound s _ h := voice_le hs.norm hl h s
      outer_approx := pitch_outer hs.norm hl
      neutral h := neutral hs.norm hl h
    }
    shape hi := shapeOf hs ⟨_, hi⟩
    symb_neg := pitch_neg σ
    same _ := pitch_same σ
    star_hat := antenna_star
    degree := Degree.lower
    decay_one := fall_one
    decay_le := fall_zone
  }

end

namespace Fit

private lemma palette [Scale] [Degree] : Nonempty Palette := by
  have hn : 0 < orderN := by have := orderN_lower; omega
  obtain ⟨F, h⟩ := DensityInterpolation.exists_pinned hn norm_leading
  obtain ⟨q, hq, hj, he, hz⟩ := h.divide hn norm_leading
  exact ⟨⟨F, h, fun u => leading⁻¹ * q u, (RegularOn.const _).mul hq,
    fun u => ((JetBound.const _).mul (hj u)).mono (by simp [norm_leading]),
    by rw [hz, inv_mul_cancel₀ leading_ne],
    fun u => by rw [mul_inv_cancel_left₀ leading_ne]; exact he u⟩⟩

end Fit

public theorem buildFit :
    WStep (Capacity) (KPop KPopBounds KBands Data Law : Response) := by
  refine Filter.Eventually.of_forall ?_
  intros
  classical
  obtain ⟨_⟩ := Fit.degree
  obtain ⟨_⟩ := Fit.palette
  obtain ⟨σ, hs⟩ := Fit.tuned
  let := Fit.pop σ
  let := install σ
  exact ⟨Fit.pop σ, Fit.population_bounds hs.norm, Fit.population_bands hs.norm,
    install σ, lawOf hs, {
      gamma_eq := Fit.voice_eq hs.norm
      symb_eq _ _ := rfl
    }⟩

end HarmonicTransfer.Dispersion

end

end OAI.MathematicalPhysics.NavierStokes
