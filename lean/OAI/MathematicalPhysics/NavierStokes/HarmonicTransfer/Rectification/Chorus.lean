module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.RectificationReading

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph

/-!
# K-wave choir and low beats

Build the leading K pressures as a sum of paired voices.
In the K band the leading axial velocity should be given by these
pressures, and axial velocity times wall displacement should
beat into low mode according to `Primaries.returns` (times
an overall scaling). See `Incidence` for application.

Besides the designed contributions, a spatial tail `wing`
comes from primary profiles not being constant across all space
(controlled as `TailAt`). Cross beats between primary and partner
are much more localized; here we can replace the primary by
its core shape with only tiny error (`return_near`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField Packet IsUltrametricDist
open scoped FastPack

variable [Scale]

/-! ## Intensity of primary pressure waves -/

section

/-- Relative accuracy from the tuning analysis. -/
abbrev fog : ℝ := Real.exp (-0.1 * Ex.x)

variable {w : Width} {t z y : 𝓡} {p : Skt} {r : ℝ}

/-! ### Modulation and demodulation -/

lemma tone_peel (p : Skt) (l) : tone l (demod l (p l)) = Pack.single l (p l) := by
  rw [tone, demod_neg]

lemma macro_peel (hp : Macro w p) (l) : Macro w (tone l (demod l (p l))) := by
  rw [tone_peel]
  apply hp.coeff
  intro i
  rcases eq_or_ne i l with rfl | h
  · exact ⟨1, by rw [Pack.single_self, one_smul]⟩
  · exact ⟨0, by rw [Pack.single_of_ne h, zero_smul]⟩

lemma tone_error (p : Skt) (l : Label) (f : TrigonometricField slab) :
    ‖p l - tone l f l‖ = ‖demod l (p l) - f‖ := by
  have eq : p l - tone l f l = tone l (demod l (p l) - f) l := by
    rw [tone_sub, Pack.sub_apply, tone_peel, Pack.single_self]
  rw [eq, tone_self, norm_demod]

lemma peeled_bound {f : TrigonometricField slab} {l : Label}
    (h : ∀ t ∈ timeTile.dom, ∀ z,
      ‖demod l (p l) (t, z) - (A : 𝓒) * Time.alpha t * f (t, z)‖ ≤ ResonanceTuning.err) :
    ‖demod l (p l) - A • (attack * f)‖ ≤ ResonanceTuning.err := by
  refine TrigonometricField.norm_le ?_
  rintro ⟨t, z⟩ hx
  rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    attack, TrigonometricField.fst_apply _ hx, Algebra.smul_def, ← mul_assoc]
  exact h t hx.1 z

/-! ### Intensity -/

def shine (f : TrigonometricField slab) := f * star f

lemma shine_real (f) : star (shine f) = shine f := by rw [shine, star_mul, star_star]

lemma shine_dc (f) (l) : dc (shine f) = tone l f * star (tone l f) := by
  rw [shine, star_tone, tone_mul_tone, add_neg_cancel, tone_dc]

lemma shine_rate {f} {l} (h : Macro w (tone l f)) : Macro w (dc (shine f)) := by
  rw [shine_dc f l]
  exact h.mul h.star

lemma shine_at (f) (x) : shine f x = f x * star (f x) := rfl

lemma shine_near {f g} (hf : ‖f‖ ≤ ‖carrierAmp‖) (hg : ‖g‖ ≤ ‖carrierAmp‖)
    {x y} (h : ‖f x - g y‖ ≤ fog) : ‖shine f x - shine g y‖ ≤ whisper := by
  rw [shine_at, shine_at, ← sub_add_sub_cancel (f x * _) (f x * star (g y)) _,
    ← mul_sub, ← sub_mul, ← star_sub]
  spend2 [hf, hg, h]

/-! ### The ideal and tapered primary envelopes -/

/-- Ideal primary profile (in pressure units A) across all space. -/
def coreLead : TrigonometricField slab := carrierAmp • attack

lemma core_size : ‖coreLead‖ ≤ ‖carrierAmp‖ := by rw [coreLead]; spend2 [norm_attack]

lemma core_at (ht : t ∈ timeTile.dom) (z) :
    coreLead (t, z) = (carrierAmp : 𝓒) * Time.alpha t := by
  rw [coreLead, TrigonometricField.smul_apply, attack,
    TrigonometricField.fst_apply _ (show (t, z) ∈ slab.dom from ⟨ht, trivial⟩),
    Algebra.smul_def]

lemma core_real : star coreLead = coreLead := by
  rw [coreLead, star_smul, star_trivial, attack_real]

lemma core_shine :
    shine coreLead = carrierAmp ^ 2 • (attack ^ 2) := by
  rw [shine, core_real, coreLead, smul_mul_assoc, mul_smul_comm, smul_smul, sq, sq]

lemma core_shine_dc : dc (shine coreLead) = carrierAmp ^ 2 • startFactor := by
  rw [core_shine, dc_smul]; rfl

lemma core_shine_dz : TrigonometricField.dz (shine coreLead) = 0 := by
  rw [core_shine, ContinuousLinearMap.map_smul_of_tower, sq attack, TrigonometricField.dz,
    TrigonometricField.pd_mul, attack, dz_fst, zero_mul, mul_zero, add_zero, smul_zero]

variable [Capacity]

open Classical in
/-- Model of the demodulated primary coefficient (pressure in units A).
For spinning lines use its actual envelope, for others the tuned shape. -/
def leading (p : Skt) (i : trios.Idx) : TrigonometricField slab :=
  if trios.Spin i then A⁻¹ • demod (trios.primary i) (p (trios.primary i))
  else attack * (carrierAmp • cut strip)

/-- Spatial tail from primary profiles deviating from the ideal. -/
def wing (p : Skt) : TrigonometricField slab :=
  ∑ i, beatWeight i • (shine (leading p i) - shine coreLead)

lemma lead_static {i} (hi : ¬trios.Spin i) (p) : leading p i = coreLead * cut strip := by
  rw [leading, ite_eq_right hi, coreLead, smul_mul_assoc, mul_smul_comm]

lemma lead_spin {i} (hi : trios.Spin i) (p) (x) :
    A • leading p i x = ResonanceTuning.env p (trios.primary i) x := by
  rw [leading, ite_eq_left hi, TrigonometricField.smul_apply, smul_inv_smul₀ (by tfast)]
  rfl

namespace Primaries

variable [Backdrop] {b : Partner trios} (hp : Primaries w b p)
include hp

lemma lead_error (i) :
    ‖demod (trios.primary i) (p (trios.primary i)) - A • leading p i‖ ≤ ResonanceTuning.err := by
  rw [leading]
  split
  · rw [smul_inv_smul₀ (by tfast), sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  · exact peeled_bound (hp.matches.main i ‹_›)

lemma lead_macro (i) : Macro w (tone (trios.primary i) (leading p i)) := by
  rw [leading]
  split
  · rw [tone_smul]
    exact (macro_peel hp.good.macro _).smul _
  · exact sounded_tone (main_note w) _

lemma lead_size (i) : ‖leading p i‖ ≤ ‖carrierAmp‖ := by
  by_cases hi : trios.Spin i
  · rw [leading, ite_eq_left hi, norm_smul, norm_demod, norm_inv, inv_mul_le_iff₀ (by tfast),
      carrierAmp, norm_cpowN (Ex.g / 2)]
    exact hp.matches.spin_size i hi
  rw [lead_static hi]
  spend2 [core_size, cut_strip.size]

lemma lead_center (i) : ∀ x ∈ slab.dom, ‖x.2‖ ≤ Real.exp (1e5 * Ex.g) →
    ‖leading p i x - coreLead x‖ ≤ fog := by
  rintro ⟨t, z⟩ hx hz
  by_cases hi : trios.Spin i
  · apply le_of_mul_le_mul_left _ (show 0 < ‖A‖ by tfast)
    rw [← norm_smul, smul_sub, lead_spin hi p, core_at hx.1, mul_comm _ (Time.alpha t),
      Algebra.smul_def, ← mul_assoc]
    exact hp.matches.spin i hi t hx.1 z (hz.trans (by tfast))
  rw [lead_static hi, TrigonometricField.mul_apply, cut_strip.one hx (hz.trans_lt (by tfast)),
    mul_one, sub_self, norm_zero]
  exact Real.exp_nonneg _

lemma lead_asleep (i) : ∀ x ∈ slab.dom, Time.alpha x.1 = 0 → leading p i x = 0 := by
  rintro ⟨t, z⟩ hx h
  change Time.alpha t = 0 at h
  by_cases hi : trios.Spin i
  · rw [leading, ite_eq_left hi, TrigonometricField.smul_apply, demod_apply' _ _ hx,
      hp.asleep i _ hx h, mul_zero, smul_zero]
  rw [lead_static hi, TrigonometricField.mul_apply, core_at hx.1, h, mul_zero, zero_mul]

lemma lead_osc {i} (hi : trios.Spin i) (ht : t ∈ timeTile.dom) (hy : ‖y - z‖ ≤ 1) :
    ‖leading p i (t, y) - leading p i (t, z)‖ ≤ fog := by
  apply le_of_mul_le_mul_left _ (show 0 < ‖A‖ by tfast)
  rw [← norm_smul, smul_sub, lead_spin hi p, lead_spin hi p]
  exact hp.matches.spin_osc i hi t ht y z (hy.trans (by tfast))

lemma lead_shine_size (i) : ‖shine (leading p i)‖ ≤ ‖J‖ := by
  rw [shine]
  spend2 [hp.lead_size i]

lemma lead_shine_dz (i) : ‖TrigonometricField.dz (shine (leading p i))‖ ≤ whisper := by
  by_cases hi : trios.Spin i
  · have h := low_unit (shine_rate (hp.lead_macro i)) Label.low_zero
    rw [dc_apply] at h
    -- Spin: the profile is not prescribed, but all we need is
    -- its near constancy on unit intervals. Use interpolation.
    refine TrigonometricField.norm_le ?_
    rintro ⟨t, z⟩ hx
    exact dz_unit_sub h hx.1 (shine (leading p i) (t, z)) fun y hy =>
      shine_near (hp.lead_size i) (hp.lead_size i) (hp.lead_osc hi hx.1 hy)
  · -- Prescribed shape varies only on the strip scale.
    have hr : ZR ‖strip‖⁻¹ (leading p i) := by
      rw [leading, ite_eq_right hi]
      exact (ZR.fst _ (by positivity)).mul (rate_smul cut_strip.rate _)
    exact (ZR.dz (hr.mul hr.star) (by tfast)).trans
      ((mul_le_mul_of_nonneg_right (hp.lead_shine_size i) (by positivity)).trans (by tfast))

lemma flank : TailAt w (wing p) where
  «macro» := by
    rw [wing, dc_sum]
    apply Macro.sum
    intro i _
    rw [dc_smul, dc_sub, core_shine_dc]
    exact ((shine_rate (hp.lead_macro i)).sub ((start_rates w).smul _)).smul _
  real := by
    simp only [wing, star_sum, star_smul, star_trivial, star_sub, shine_real]
  size := by
    have hc : ‖shine coreLead‖ ≤ ‖J‖ := by rw [shine]; spend2 [core_size]
    rw [wing]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    spend2 [hp.lead_shine_size i, hc, norm_beatWeight]
  dz := by
    rw [wing, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun i _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, core_shine_dz, sub_zero,
      norm_smul, norm_beatWeight, one_mul]
    exact hp.lead_shine_dz i
  center := by
    intro x hx hz
    rw [wing, TrigonometricField.sum_apply]
    refine norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun i _ => ?_
    rw [TrigonometricField.smul_apply, norm_smul,
      norm_beatWeight, one_mul, TrigonometricField.sub_apply]
    exact shine_near (hp.lead_size i) core_size (hp.lead_center i x hx hz)
  asleep := by
    rintro ⟨t, z⟩ hx h
    change Time.alpha t = 0 at h
    rw [wing, TrigonometricField.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [TrigonometricField.smul_apply, TrigonometricField.sub_apply,
      shine_at, shine_at, hp.lead_asleep i _ hx h,
      core_at hx.1, h, mul_zero, zero_mul, sub_self, smul_zero]

end Primaries

end

/-!
## The K-frequency beat calculation

We first assemble a model pressure out of the primary and partner waves.
Then the leading K-band axial velocity and wall displacement can be
expressed in terms of the same waves, up to different multipliers on
the different selected frequencies.

The rectification calculation calls for extracting *temporal* low
coefficients in a product of these two. The choice of distinct
frequencies makes this purely diagonal in voice index, but each voice
still produces a nontrivial cross term — it contains a pair of waves.
-/

section

/-- The absolute normalized K-frequency multiplier. -/
def key (l : Label) := |fixed (Label.a l)|

lemma key_norm {l : Label} (hl : l.isK) : ‖key l‖ = 1 := by
  rw [key, norm_abs_eq_norm, norm_fixed (fun h => Label.a_eq_zero.mp h hl)]

variable [Capacity] [Backdrop]

def backing (b : Partner trios) (i) := attack * palette b i

/-- One voice in the choir, primary plus partner, with a single time label. -/
def voice (b) (p) (i) :=
  tone (trios.primary i) (leading p i) + tone (trios.partner i) (backing b i)

/-- Leading K-band axial velocity (and pressure) in units A. -/
def chorus (b) (p) :=
  ∑ i, both (voice b p i)

/-- Leading K-band displacement in units A/K. -/
def reply (b) (p) :=
  ∑ i, (beatWeight i / 2) • both (voice b p i)

variable (b : Partner trios) (p : Skt)

lemma voice_grade (i) : Grade (trios.line i) (voice b p i) :=
  (On.tone (p := fun l => Label.tl l = trios.line i) (trios.tl_primary i) _).add
    (On.tone (trios.tl_partner i) _)

lemma voice_k (i) : On Label.isK (both (voice b p i)) :=
  ((On.tone (trios.active_primary i).isK _).add (On.tone (trios.active_partner i).isK _)).both
    (fun _ => Label.isK_neg.mpr)

lemma chorus_k : On Label.isK (chorus b p) :=
  On.sum _ (fun i _ => voice_k b p i)

lemma reply_k : On Label.isK (reply b p) :=
  On.sum _ (fun i _ => (voice_k b p i).smul _)

lemma chorus_real : star (chorus b p) = chorus b p := by
  rw [chorus, star_sum]
  exact Finset.sum_congr rfl fun _ _ => star_both _

lemma key_voice (i) {l} (hn : both (voice b p i) l ≠ 0) :
    key l = |fixed (TL.a (trios.line i))| := by
  change |fixed (TL.a (Label.tl l))| = _
  by_cases h : Label.tl l = trios.line i
  · rw [h]
  by_cases h' : Label.tl l = -trios.line i
  · rw [h', map_neg, fixed_neg, abs_neg]
  rw [both, Pack.add_apply, voice_grade b p i l h,
    (voice_grade b p i).star l h', add_zero] at hn
  exact (hn rfl).elim

lemma key_reply (l) : key l • reply b p l = chorus b p l := by
  rw [reply, chorus, Pack.sum_apply, Pack.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pack.smul_apply, smul_smul]
  by_cases h : both (voice b p i) l = 0
  · rw [h, smul_zero]
  have hz : key l ≠ 0 := by
    apply norm_pos_iff.mp
    rw [key_voice b p i h, norm_abs_eq_norm, norm_fixed (trios.a_ne i)]
    exact zero_lt_one
  rw [beatWeight, ← key_voice b p i h, ← mul_div_assoc, mul_div_cancel₀ _ hz,
    div_self (by norm_num), one_smul]

/-! ### Reading off voices -/

lemma chorus_voice (i) {l} (hl : Label.tl l = trios.line i) :
    chorus b p l = voice b p i l := by
  have hstar (j) : star (voice b p j) l = 0 :=
    (voice_grade b p j).star l (fun h => trios.line_ne_neg i j (hl.symm.trans h))
  rw [chorus, Pack.sum_apply, Fintype.sum_eq_single i, both, Pack.add_apply, hstar, add_zero]
  intro j hj
  rw [both, Pack.add_apply, hstar, add_zero]
  exact voice_grade b p j l (fun h => hj (trios.line_injective (h.symm.trans hl)))

lemma chorus_primary (i) :
    chorus b p (trios.primary i) =
      tone (trios.primary i) (leading p i) (trios.primary i) := by
  rw [chorus_voice b p i (trios.tl_primary i), voice, Pack.add_apply,
    tone_of_ne _ (trios.primary_ne_partner i i), add_zero]

lemma chorus_partner (i) :
    chorus b p (trios.partner i) =
      tone (trios.partner i) (backing b i) (trios.partner i) := by
  rw [chorus_voice b p i (trios.tl_partner i), voice, Pack.add_apply,
    tone_of_ne _ (trios.primary_ne_partner i i).symm, zero_add]

lemma chorus_rest {l} (h : ∀ i, l ≠ trios.primary i ∧ l ≠ -trios.primary i ∧
    l ≠ trios.partner i ∧ l ≠ -trios.partner i) : chorus b p l = 0 := by
  rw [chorus, Pack.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨ha, hb, hc, hd⟩ := h i
  rw [voice, both_add, Pack.add_apply, both_tone_of_ne _ _ _ ha hb,
    both_tone_of_ne _ _ _ hc hd, add_zero]

namespace Primaries

variable {b p} {w : Width} (hp : Primaries w b p)
include hp

lemma backing_size (i) : ‖backing b i‖ ≤ ‖J‖ := by
  have h : ‖palette b i‖ ≤ Real.exp (0.9 * Ex.g) := ((preset_valid hp.box).aux i).size
  rw [backing]
  spend2 [norm_attack, h]

lemma voice_size (i) : ‖both (voice b p i)‖ ≤ ‖J‖ := by
  refine (norm_both ..).trans ((norm_add_le_max ..).trans ?_)
  rw [norm_tone, norm_tone]
  exact max_le ((hp.lead_size i).trans (by tfast)) (hp.backing_size i)

lemma chorus_size : ‖chorus b p‖ ≤ ‖J‖ :=
  norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => hp.voice_size i

lemma reply_size : ‖reply b p‖ ≤ ‖J‖ := by
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  spend2 [hp.voice_size i, norm_beatWeight]

lemma primary_error (i) :
    ‖(p - A • chorus b p) (trios.primary i)‖ ≤ ResonanceTuning.err := by
  rw [Pack.sub_apply, Pack.smul_apply, chorus_primary, ← Pack.smul_apply, ← tone_smul, tone_error]
  exact hp.lead_error i

lemma partner_error (i) :
    ‖(p - A • chorus b p) (trios.partner i)‖ ≤ ResonanceTuning.err := by
  rw [Pack.sub_apply, Pack.smul_apply, chorus_partner, ← Pack.smul_apply, ← tone_smul, tone_error]
  exact peeled_bound (hp.matches.aux i)

lemma error : ‖p - A • chorus b p‖ ≤ ResonanceTuning.err := by
  let e := p - A • chorus b p
  have hs : star e = e := by
    unfold e
    rw [star_sub, hp.good.real, star_smul, star_trivial, chorus_real]
  change ‖e‖ ≤ _
  refine Pack.norm_le fun l => ?_
  by_contra h
  have hpos {k} (hk : ‖e k‖ ≤ ResonanceTuning.err) : l ≠ k := by rintro rfl; exact h hk
  have hneg {k} (hk : ‖e k‖ ≤ ResonanceTuning.err) : l ≠ -k := by
    apply hpos
    rwa [← hs, Pack.star_apply, norm_star, neg_neg]
  have hl (i) : l ≠ trios.primary i ∧ l ≠ -trios.primary i ∧
      l ≠ trios.partner i ∧ l ≠ -trios.partner i :=
    ⟨hpos (hp.primary_error i), hneg (hp.primary_error i),
      hpos (hp.partner_error i), hneg (hp.partner_error i)⟩
  apply h
  rw [show e l = _ from Pack.sub_apply p _ l, Pack.smul_apply, chorus_rest _ _ hl,
    smul_zero, sub_zero]
  exact hp.matches.rest l hl

end Primaries

/-! ### Low beats -/

lemma chorus_beat :
    lowPart (reply b p * chorus b p) =
      ∑ i, beatWeight i • (voice b p i * star (voice b p i)) := by
  rw [reply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, chorus, Finset.mul_sum, map_sum, Fintype.sum_eq_single i]
  · rw [(voice_grade b p i).self (trios.line_ne_neg i i), smul_smul,
      div_mul_cancel₀ _ (by norm_num)]
  · intro j hj
    exact (voice_grade b p i).cross (voice_grade b p j)
      (fun h => hj (trios.line_injective h.symm)) (trios.line_ne_neg i j)

/-- The beat with the partner as a function of the leading envelope. -/
def returnWave (i : trios.Idx) (f : TrigonometricField slab) : Skt :=
  beatWeight i • both (tone (beat i) (f * star (backing b i)))

lemma voice_beat (i) : beatWeight i • (voice b p i * star (voice b p i)) =
    beatWeight i • dc (shine (leading p i)) + beatWeight i • dc (shine (backing b i)) +
    returnWave b i (leading p i) := by
  rw [returnWave, voice, shine_dc _ (trios.primary i), shine_dc _ (trios.partner i)]
  have e : tone (beat i) (leading p i * star (backing b i)) =
      tone (trios.primary i) (leading p i) * star (tone (trios.partner i) (backing b i)) := by
    rw [star_tone, tone_mul_tone, beat, sub_eq_add_neg]
  rw [e, ← smul_add, ← smul_add, both, star_mul, star_star, star_add,
    add_mul, mul_add, mul_add]
  congr 1
  abel

lemma returnWave_core (i) : returnWave b i coreLead = startFactor *
    ((beatWeight i * carrierAmp) • both (tone (beat i) (star (palette b i)))) := by
  rw [mul_smul_comm, mul_both _ _ start_real, startFactor, dc_mul_tone,
    returnWave, backing, coreLead, star_mul', attack_real, smul_mul_assoc,
    ← mul_assoc, ← sq, tone_smul, both_smul, smul_smul]

lemma sum_core :
    ∑ i, returnWave b i coreLead = startFactor * linear (palette b) := by
  rw [linear, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => returnWave_core b i

omit [Backdrop] in
lemma sum_lead :
    ∑ i, beatWeight i • dc (shine (leading p i)) =
      dc (wing p) + startFactor * (basic • (1 : Skt)) := by
  rw [wing, dc_sum, mul_smul_comm, mul_one, basic, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dc_smul, dc_sub, core_shine_dc, smul_sub, smul_smul, sub_add_cancel]

lemma sum_back :
    ∑ i, beatWeight i • dc (shine (backing b i)) =
      startFactor * dc (partnerSelf (palette b)) := by
  rw [partnerSelf, dc_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shine, backing, star_mul', attack_real, mul_mul_mul_comm attack,
    dc_smul, mul_smul_comm, startFactor, sq, dc_mul]

namespace Primaries

variable {b p} {w : Width} (hp : Primaries w b p)
include hp

lemma return_near (i) :
    ‖returnWave b i (leading p i) - returnWave b i coreLead‖ ≤ whisper := by
  rw [returnWave, returnWave, ← smul_sub, ← both_sub, ← tone_sub, ← sub_mul, norm_smul,
    norm_beatWeight, one_mul]
  refine (norm_both _).trans ((norm_tone ..).trans_le (TrigonometricField.norm_le fun x hx => ?_))
  rw [TrigonometricField.mul_apply, TrigonometricField.sub_apply, TrigonometricField.star_apply]
  by_cases hz : ‖x.2‖ ≤ Real.exp (1e5 * Ex.g)
  · spend2 [hp.lead_center i x hx hz, hp.backing_size i]
  rw [backing, TrigonometricField.mul_apply, palette_short b i x hx
    (lt_trans (by tfast) (lt_of_not_ge hz)), mul_zero, star_zero, mul_zero, norm_zero]
  exact Real.exp_nonneg _

/-- All low K beats. -/
lemma returns :
    ‖lowPart (reply b p * chorus b p) -
      (dc (wing p) + startFactor * (background + variation (paint b)))‖ ≤ whisper := by
  rw [chorus_beat, Finset.sum_congr rfl (fun i _ => voice_beat b p i),
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_lead, sum_back,
    background, add_assoc (basic • _), ← variation_palette hp.box, variation,
    ← add_assoc (basic • _), mul_add, mul_add, ← sum_core,
    ← add_assoc (dc (wing p)), ← add_assoc (dc (wing p)), add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  exact norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun i _ => hp.return_near i

end Primaries

end

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
