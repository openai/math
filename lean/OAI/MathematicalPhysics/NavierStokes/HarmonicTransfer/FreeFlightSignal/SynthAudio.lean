module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Hush
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedLocalization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.StandardScale.Elem
import OAI.Analysis.AsymptoticField.FourierTransform.Estimate
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic

/-!
# Decomposing a clip in frequency

Paper II A6.8. Our clip will have a time-dependent rate. We need both
the compact frequency support from its fastest rate, and the estimates
with a rate relative to frequency itself. We split at frequency $T^{.1}$,
then allocate spatial modes for synthesizing the higher frequencies.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.AsymptoticField.FourierTransform
open SeparatedParameters StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Filter Function Topology
open scoped FastPack

/-! ## Temporal spectrum of the clip -/

variable [Scale] [Params]

namespace Audio

private theorem decay {B : ℝ} {ξ : 𝓡} (hx : ξ ≠ 0) (vs : List 𝓡)
    (hv : ∀ v ∈ vs, ‖v‖ ≤ ‖ξ‖)
    {f : 𝓡 → 𝓒} (hf : Test f) (n : ℕ)
    (hj : ∀ t, JetBound {v | ‖v‖ ≤ tick t} f t
      (B / tick t * (‖ξ‖ * tick t) ^ n)) :
    ‖cds univ vs (icft f) ξ‖ ≤ B := by
  -- n counts how many parts integrations will be used. Each
  -- derivative of the spectral density brings an extra time-coordinate
  -- factor and increases n. At n = 0 use critical dt/t estimate.
  induction vs using List.reverseRecOn generalizing f n with
  | nil =>
    change ‖icft f ξ‖ ≤ B
    induction n generalizing f with
    | zero =>
      apply norm_icft_le hf.whole
      intro t
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_left (le_tick t) (norm_nonneg _)).trans
        ((le_div_iff₀ (tick_pos _)).mp ?_)
      simpa using (hj t).norm
    | succ n ih =>
      obtain ⟨_, hs⟩ := hf.exists_short
      suffices h : ‖icft (dirDerivWithin univ ξ⁻¹ f) ξ‖ ≤ B by
        simpa [icft_dirDerivWithin hf.reg hs, norm_mul, hx] using h
      refine ih (hf.cd _) (fun t => ?_)
      have hp := tick_pos t
      refine ((hj t).dirDerivWithin_of_ball_subset hp (fun x h => ?_) _).mono ?_
      · simpa using h
      · rw [norm_inv, pow_succ]
        have := norm_pos_iff.mpr hx
        exact le_of_eq (by field_simp)
  | append_singleton vs v ih =>
    rw [cds_append, cds_cons, cds_nil, dirDerivWithin_icft hf.whole]
    rw [show (fun x : 𝓡 => cI * v * x * f x) =
      (fun x : 𝓡 => cI * v * (x * f x)) from funext (fun x => mul_assoc ..)]
    refine ih (fun w hw => hv w (List.mem_append_left _ hw)) (hf.x_mul.const_mul _)
      (n + 1) (fun t => ?_)
    have j : JetBound {v | ‖v‖ ≤ tick t} (fun x => x) t (tick t) :=
      JetBound.id (le_tick t) (fun _ h => h)
    have h : ‖cI * v‖ ≤ ‖ξ‖ := by simpa using hv v (by simp)
    exact (((JetBound.const _).mono h).mul (j.ofReal.mul (hj t))).mono
      (le_of_eq (by ring))

end Audio

variable [Capacity]

/-- Temporal Fourier density (reconstruction phase: minus sign). -/
def tone (g : Clip) (i : Fin degree) : 𝓡 → 𝓒 := icft (g i)

namespace Tape

variable {g : Clip} {a : ℝ} (h : Tape g a)
include h

theorem real_apply (i t) : star (g i t) = g i t := by
  rw [← TrigonometricField.star_apply, ← Pi.star_apply, h.real]

theorem band (i) : FourierTransform.Band (g i) ‖Slot.t0‖⁻¹ := by
  refine ⟨a, fun t => (h.jet i t).mono_set (fun v hv => ?_)⟩
  change ‖v‖ * _ ≤ _ at hv
  rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr Slot.t0_pos.ne')] at hv
  exact hv.trans (le_max_left _ _)

theorem test_clip (i) : Test (g i) :=
  ⟨(g i).reg, ⟨_, h.short i⟩, _, h.band i⟩

theorem regular_tone (i) : Regular (tone g i) := (h.test_clip i).icft.reg

theorem short_tone (i) : Short (tone g i) ‖Slot.t0‖⁻¹ :=
  (h.band i).short_icft (h.test_clip i) (by positivity)

/-- At relative rates. The critical inverse-frequency decay will let
us pay for the frequency Jacobian in the programming. -/
theorem jet_tone (i) {ξ : 𝓡} (hx : ξ ≠ 0) :
    JetBound {v | ‖v‖ ≤ ‖ξ‖} (tone g i) ξ (a / ‖ξ‖) := by
  refine ⟨(h.regular_tone i).regAt univ_mem, fun vs hv =>
    Audio.decay hx vs hv (h.test_clip i) 1 (fun t => (h.jet i t).mono ?_)⟩
  rw [pow_one]
  trop [h.nonneg, tick_pos t, norm_pos_iff.mpr hx]

theorem tone_neg (i ξ) : tone g i (-ξ) = star (tone g i ξ) := by
  have wf := (h.test_clip i).whole
  rw [tone, ← Pi.star_apply, ← icft_conj_reflect wf]
  simp only [h.real_apply, icft_eq, cft_reflect wf]

end Tape

namespace Audio

variable {a : ℝ} {g : Clip}

-- Positive-frequency integration.
omit [Params] [Capacity] in
private theorem cre_half {r : 𝓡} {f : 𝓡 → 𝓒} (hf : NearlyInternal f)
    (h : ∀ x, cre (f (-x)) = cre (f x)) :
    cre (intervalIntegral (-r) r f) = 2 * cre (intervalIntegral 0 r f) := by
  have u (s : Set 𝓡) := hf.mono (subset_univ s)
  rw [← intervalIntegral_add_adjacent (b := 0) (u _) (u _), map_add, two_mul, add_left_inj]
  rw [← intervalIntegral_clm (u _), ← intervalIntegral_clm
    (u _), intervalIntegral_symm (u _).cre, neg_eq_iff_eq_neg]
  simpa [h] using (intervalIntegral_affine (a := 0) (b := r) (c := 0) (d := -1) (u _).cre).symm

/-! ## The high-frequency gate -/

section
omit [Params] [Capacity]

abbrev limit : 𝓡 := cpowN 0.1
abbrev threshold : 𝓡 := limit / 2

def high (ξ : 𝓡) := 1 - ccut limit ξ

theorem limit_pos : (0 : 𝓡) < limit := cpowN_pos _

theorem threshold_pos : (0 : 𝓡) < threshold := half_pos limit_pos

theorem gate (ξ : 𝓡) : JetBound {v | ‖v‖ ≤ ‖ξ‖} (ccut limit) ξ 1 :=
  (cjet_ccut limit_pos ξ).mono_set fun v hv => show ‖v‖ ≤ _ from le_max_of_le_left hv

end

def treble (g : Clip) (i : Fin degree) (ξ : 𝓡) : 𝓒 := high ξ • tone g i ξ

/-- Response sought from the synthesis. No negative frequencies need be
integrated; we take twice the real part. -/
def listen (r : 𝓡) (g : Clip) (i : Fin degree) (t : 𝓡) : 𝓡 :=
  2 * cre (intervalIntegral threshold r fun ξ => wave (-t * ξ) * treble g i ξ)

theorem regular_treble (h : Tape g a) (i) : Regular (treble g i) :=
  ((RegularOn.const _).sub (regular_ccut _)).smul (h.regular_tone i)

theorem jet_treble (h : Tape g a) (i) {ξ} (hp : 0 < ξ) :
    JetBound {v | ‖v‖ ≤ ‖ξ‖} (treble g i) ξ (a / ‖ξ‖) :=
  ((((JetBound.const _).mono norm_one.le).sub_same (gate _)).smul
    (h.jet_tone i hp.ne')).mono (by simp)

theorem treble_window (h : Tape g a) {i ξ} (hs : treble g i ξ ≠ 0) :
    threshold < |ξ| ∧ ‖ξ‖ ≤ ‖Slot.t0‖⁻¹ := by
  constructor
  · by_contra! hx
    exact hs (by rw [treble, high, ccut_eq_one limit_pos hx, sub_self, zero_smul])
  · by_contra! hx
    exact hs (by rw [treble, h.short_tone i hx, smul_zero])

private theorem listen_eq (h : Tape g a) {r : 𝓡}
    (hp : 0 < r) (hr : ‖Slot.t0‖⁻¹ < ‖r‖) (i s) :
    cre (g i s - cmul (fun ξ => (ccut limit ξ : 𝓒)) (g i) s) = listen r g i s := by
  have m := test_ccut limit_pos
  have low := m.cmul (h.test_clip i)
  let f := (g i : 𝓡 → 𝓒) - cmul (fun ξ => (ccut limit ξ : 𝓒)) (g i)
  have test : Test f := (h.test_clip i).sub low
  -- Even cutoff; removing the low pass puts 'treble' in the spectrum.
  have tone' : icft f = treble g i := by
    funext ξ
    rw [icft_eq, treble, tone, icft_eq]
    dsimp only [f]
    rw [cft_sub (h.test_clip i).whole low.whole, cft_cmul m (h.test_clip i).whole,
      Pi.sub_apply, Pi.mul_apply, ccut_neg, high, Algebra.smul_def, map_sub, map_one]
    ring
  -- Invert. Use symmetry for positive frequencies only, and coverage through r.
  change cre (f s) = _
  have chunks : Test (treble g i) := tone' ▸ test.icft
  have wf := (chunks.modulate (-s)).whole
  have band : Short (treble g i) ‖Slot.t0‖⁻¹ :=
    fun _ hx => by rw [treble, h.short_tone i hx, smul_zero]
  rw [← test.cft_icft, tone', cft, wf.eq_intervalIntegral
    (band.mul_left _) hp hr, cre_half wf.ni, listen]
  · congr 2
    refine (wf.ni.onSet).intervalIntegral_eq_of_support
      ordConnected_Ici le_rfl hp.le threshold_pos.le hp.le
      (fun ξ (hx : 0 ≤ ξ) ne => ?_)
    obtain ⟨lo, hi⟩ := treble_window h (mul_ne_zero_iff.mp ne).2
    rw [abs_of_nonneg hx] at lo
    have hi' := (col_lt hp.le (hi.trans_lt hr)).le
    exact ⟨⟨hx, hi'⟩, lo.le, hi'⟩
  · intro ξ
    rw [mul_neg, ← star_wave, treble, treble, h.tone_neg, high, high, ccut_neg,
      ← star_trivial (1 - ccut limit ξ), ← star_smul, ← star_mul', cre_star, star_trivial]

/-- The skipped part is a low-pass multiplier. -/
theorem jet_dropped (h : Tape g a) {r : 𝓡}
    (hp : 0 < r) (hr : ‖Slot.t0‖⁻¹ < ‖r‖) (i t) :
    JetBound hushCap (fun t => cre (g i t) - listen r g i t) t a := by
  have m := test_ccut limit_pos
  have jet := cjet_cmul_low (x := t) (g i).reg (fun t => (h.jet i t).norm)
    m (fun ξ => (gate ξ).ofReal) ((short_ccut limit_pos).map _ (map_zero _))
  rw [one_mul] at jet
  simp_rw [← listen_eq h hp hr, map_sub, sub_sub_cancel]
  exact jet.cre.mono_set (fun v (hv : ‖v‖ ≤ Real.exp (-0.1)) =>
    show ‖v‖ * ‖limit‖ ≤ 1 from by rw [limit, norm_cpowN]; trop [hv])

theorem disc_tone {γ : 𝓡 → Clip} (hd : Disc γ) (h : ∀ z, ‖z‖ < 1 → Tape (γ z) a)
    (i ξ) : Disc (fun z => tone (γ z) i ξ) := by
  simp_rw [tone, icft_eq, cft]
  have hf z hz := (((h z hz).test_clip i).modulate (- -ξ)).whole
  have dp : Disc (fun z => intervalIntegral (-1) 1 fun t => wave (- -ξ * t) * γ z i t) :=
    Disc.ci (fun t _ => (Disc.const _).mul
      (TrigonometricField.disc_iff.mp (hd.apply i) t (mem_univ _)))
      (fun z hz => (hf z hz).ni.onSet)
  refine (Disc.const _).mul (dp.congr fun z hz => ?_)
  have hs : Short (fun t => wave (- -ξ * t) * γ z i t) (Real.exp (-0.1)) :=
    fun t ht => mul_eq_zero_of_right _ ((h z hz).short i ht)
  exact ((hf z hz).eq_intervalIntegral hs one_pos
    (by rw [norm_one, Real.exp_lt_one_iff]; norm_num)).symm

theorem disc_treble {γ : 𝓡 → Clip} (hd : Disc γ) (h : ∀ z, ‖z‖ < 1 → Tape (γ z) a)
    (i ξ) : Disc (fun z => treble (γ z) i ξ) :=
  (Disc.const _).smul (disc_tone hd h i ξ)

end Audio

end HarmonicTransfer.FreeFlightSignal

/-! ## Allocating spatial modes

For the synthesis (Paper II A6.8) we use spatial modes in the ripple
range. We need a partition of unity in log frequency. In each piece
there must be a mode (and even a whole finite string of consecutive modes)
with the *difference* of log frequencies close to a prescribed residue
modulo the safe-speed pitch. We may use as many modes as necessary;
the count only has to be sub-power.

-/

namespace HarmonicTransfer.FreeFlightSignal.Audio
open Analysis.AsymptoticField Set SpeedLocalization
open scoped FastPack

variable [Scale]

abbrev modeMax : 𝓡 := modeMin ^ 2
abbrev modes := irange modeMin modeMax

variable {k : 𝓡}

theorem pos_mode (hk : k ∈ modes) : 0 < k :=
  modeMin_pos.trans_le (mem_irange.mp hk).2.1

theorem pos_column (hk : k ∈ modes) (j : ℕ) : 0 < k + j :=
  add_pos_of_pos_of_nonneg (pos_mode hk) (by positivity)

theorem norm_column (hk : k ∈ modes) (j : ℕ) : ‖k + j‖ = 1 := by
  obtain ⟨_, lo, hi⟩ := mem_irange.mp hk
  unfold modeMax at hi
  ctrop (mode := fine) [modeMin_pos, lo, hi, norm_modeMin,
    show k ≤ k + j from le_add_of_nonneg_right (by positivity)]

theorem norm_size : ‖isize modeMin modeMax‖ ≤ 1 := by
  have h : isize modeMin modeMax ≤ modeMax + 1 :=
    max_le ((sub_le_self _ (modeMin_pos.le.trans (le_cceil _))).trans
      (by gcongr; exact cfloor_le _)) (by unfold modeMax; positivity)
  apply (norm_mono (isize_nonneg _ _) h).trans
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (by simp [modeMax, norm_modeMin])

private theorem log_step (j : ℕ) {a b} (ha : modeMin ≤ a) (hab : a ≤ b)
    (hb : b ≤ a + j) : |clog b - clog a| ≤ 1 / 4 := by
  have hp := modeMin_pos.trans_le ha
  rw [abs_of_nonneg (sub_nonneg.mpr (clog_le_clog hp hab)),
    ← clog_div (hp.trans_le hab).ne' hp.ne']
  refine (clog_le_sub_one_of_pos (div_pos (hp.trans_le hab) hp)).trans ?_
  rw [div_sub_one hp.ne', div_le_iff₀ hp]
  have h : b - a ≤ j := sub_le_iff_le_add'.mpr hb
  exact h.trans (by ctrop [modeMin_big, modeMin_pos, ha])

variable [ChargingGeometry.Selected]

def shade (x : 𝓡) := lit (-(1 / 2)) (1 / 2) (gap x)

private theorem sky : SkyMask shade := ringlet (by tiny_linarith only) (by tiny_linarith only)

/-- The log mode window is much wider than the grid pitch. Thus by
choosing a suitable mode, its subtraction places us in the mask. -/
private theorem place (x : 𝓡) :
    ∃ k ∈ modes, shade (x - clog k) = 1 := by
  let z := clog modeMin
  let y := z + z / 2
  let d := gap (x - y)
  have bd : d ≺ₐ z := by
    have e : |d| ≤ ChargingGeometry.grid.pitch / 2 :=
      abs_cbar_le_half ChargingGeometry.grid.pitch_pos _
    unfold z
    rw [clog_modeMin]
    ctrop [e, ChargingGeometry.grid.pitch_upper]
  have zp : 0 < z := by unfold z; rw [clog_modeMin]; exact crpow_pos clogN_pos.ne' _
  have zb : 1 ≺ₐ z := by unfold z; rw [clog_modeMin]; ctrop
  have zs : z ≺ₐ clogN := by unfold z; rw [clog_modeMin]; ctrop
  let a := cexp (y + d)
  obtain ⟨ap, e, _⟩ := small_exp (show y + d ≺ₐ clogN by ctrop [zs, bd])
  change clog a = _ at e
  have ca : ChargingGeometry.grid.Center (x - clog a) := by
    rw [e, ← sub_sub]
    exact center_offset _
  have lo : modeMin ≤ a := by
    rw [← clog_le_clog_iff modeMin_pos ap, e]
    unfold y
    rw [add_assoc]
    exact le_add_of_nonneg_right (by rw [← neg_le_iff_add_nonneg]; ctrop [zp, bd])
  let k := cceil a
  have le : a ≤ k := le_cceil _
  have q := log_step 1 lo le (by simpa using (cceil_lt_add_one a).le)
  have g : |gap (x - clog k)| ≤ 1 / 4 := by
    have qe : |x - clog k - (x - clog a)| ≤ 1 / 4 := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact q
    rw [gap_at ca (qe.trans (by tiny_linarith only))]
    exact qe
  have hi : k ≤ modeMax := by
    rw [modeMax, sq, ← clog_le_clog_iff (ap.trans_le le) (mul_pos modeMin_pos modeMin_pos),
      clog_mul modeMin_pos.ne' modeMin_pos.ne']
    have small : d + 1 / 4 ≤ z / 2 := by ctrop [zp, zb, bd]
    change clog k ≤ z + z
    unfold y at e
    tiny_linarith only [(abs_le.mp q).2, e, small]
  obtain ⟨gl, gr⟩ := abs_le.mp g
  exact ⟨k, mem_irange.mpr ⟨cceil_mem _, lo.trans le, hi⟩,
    lit_one (by tiny_linarith only [gl]) (by tiny_linarith only [gr])⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {S : Set X}

/-- Frequency selector masks before normalization. Here `l` is the
spatial frequency spacing, `k` a base mode index, `x` the log temporal
frequency. -/
def raw (l k x : 𝓡) := shade (x - clog l - clog k)

private theorem raw_mask (l k) : SkyMask (raw l k) := by
  unfold raw
  simp_rw [sub_sub, sub_eq_neg_add]
  simpa only [one_mul] using sky.affine (-(clog l + clog k)) 1 norm_one.le

private theorem reg_raw (l) {k x : X → 𝓡} (hk : RegularOn k S) (hm : MapsTo k S modes)
    (hx : RegularOn x S) :
    RegularOn (fun p => raw l (k p) (x p)) S :=
  sky.reg.after ((hx.sub (RegularOn.const _)).sub (hk.clog fun _ hp => (pos_mode (hm hp)).ne'))

def total (l x : 𝓡) : 𝓡 := isum modeMin modeMax (fun k => raw l k x)

private theorem large (l x) : 1 ≤ total l x := by
  obtain ⟨k, hk, e⟩ := place (x - clog l)
  change raw l k x = _ at e
  unfold total
  exact e.ge.trans (le_isum (f := fun k => raw l k x)
    (reg_raw l RegularOn.id (mapsTo_id modes) (RegularOn.const x)).ni
    (fun _ _ => (raw_mask _ _).nonneg _) hk)

private theorem ne (l x) : total l x ≠ 0 := (one_pos.trans_le (large l x)).ne'

private theorem good (l) :
    Regular (total l) ∧ ∀ x, JetBound unitDirs (total l) x 1 := by
  have hd : DiscRegion 𝓡 univ unitDirs :=
    .univ_norm one_pos
  obtain ⟨hr, hj⟩ := regularOn_cjet_isum (f := fun x k => raw l k x)
    (a := modeMin) (b := modeMax) hd
    (reg_raw l RegularOn.id.snd (fun _ hp => hp.2) RegularOn.id.fst).ni
    (fun _ _ => (raw_mask _ _).reg)
    (fun _ _ x _ => ((raw_mask _ _).cjet x).mono ((raw_mask _ _).norm_le x))
  exact ⟨hr, fun x => (hj x trivial).mono (by simpa using norm_size)⟩

/-- Frequency selector partition. -/
def selector (l k ξ : 𝓡) := (total l (clog ξ))⁻¹ * raw l k (clog ξ)

theorem jet_selector (l k) {ξ} (hx : 0 < ξ) :
    JetBound {v | ‖v‖ ≤ ‖ξ‖} (selector l k) ξ 1 := by
  have m := raw_mask l k
  have h : 1 ≤ ‖total l (clog ξ)‖ := by simpa using norm_mono zero_le_one (large l (clog ξ))
  have j := (((good l).2 _).inv (ne l _) h).mul ((m.cjet _).mono (m.norm_le _))
  exact (j.comp_ball (cjet_clog hx.ne')).mono (by simp)

theorem reg_selector (l) {j ξ : X → 𝓡} (hj : RegularOn j S) (hm : MapsTo j S modes)
    (hx : RegularOn ξ S) (hp : MapsTo ξ S (Ioi 0)) :
    RegularOn (fun p => selector l (j p) (ξ p)) S :=
  let g := hx.clog (fun _ h => ne_of_gt (hp h))
  (((good l).1.inv (fun _ _ => ne l _)).after g).mul (reg_raw l hj hm g)

theorem isum_selector (l ξ) : isum modeMin modeMax (fun k => selector l k ξ) = 1 := by
  change isum _ _ (fun k => (total l (clog ξ))⁻¹ • raw l k (clog ξ)) = 1
  rw [isum_smul (reg_raw l RegularOn.id (mapsTo_id modes) (RegularOn.const _)).ni]
  exact inv_mul_cancel₀ (ne l _)

/-- A selected mode works for all columns (spatial frequencies differing
only by ordinary multiples of the spacing). -/
theorem selector_near {l v} (hl : 0 < l) (hk : k ∈ modes) (hv : 0 < v) (j : ℕ)
    (h : selector l k (l * (k + j) * v) ≠ 0) :
    |gap (clog v)| ≤ 1 := by
  let y := clog (l * (k + j) * v) - clog l - clog k
  have hm : |gap y| ≤ 1 / 2 := abs_le.mpr (lit_mem (mul_ne_zero_iff.mp h).2)
  have q : |clog v - y| ≤ 1 / 4 := by
    unfold y
    rw [abs_sub_comm, clog_mul (mul_pos hl (pos_column hk j)).ne' hv.ne',
      clog_mul hl.ne' (pos_column hk j).ne', add_assoc, add_sub_cancel_left,
      sub_right_comm, add_sub_cancel_right]
    exact log_step j (mem_irange.mp hk).2.1 (le_add_of_nonneg_right (by positivity)) le_rfl
  rw [gap_shift (hm.trans (by tiny_linarith only)) (q.trans (by tiny_linarith only))]
  exact (abs_add_le ..).trans ((add_le_add hm q).trans (by tiny_linarith only))

end HarmonicTransfer.FreeFlightSignal.Audio

end

end OAI.MathematicalPhysics.NavierStokes
