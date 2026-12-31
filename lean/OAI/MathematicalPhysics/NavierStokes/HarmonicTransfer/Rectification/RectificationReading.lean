module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PlateFacts

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules

/-!
# Jet readout: response from rectification

At the measurement times, after accounting for bias, the output
is approximately the linear targeting map of partner amplitudes
(`response_error`). Indeed it reads only low temporal band,
jet from the keel nearly cancels the incident velocity, and
self beats of the small control partners are negligible.

Assumes quiet low inner flux in center and the rectification formula
(`Formula`). Also `Commanded` bounds for the control signal, and
coarser leading plate contribution from the same formula, `Formula.coarse`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-! ## Controlled contribution and its axial probe -/

section

variable {w : Width} {p : Skt} {i : Label} {t z : 𝓡} {r : ℝ}

/-! ### Low-label calculus at unit scale -/

lemma low_unit (hp : Macro w p) (hi : i.low) : ZR 1 (p i) := by
  have h := (hp.wide.z i).rate
  rw [TrigonometricField.zenv_zero_freq (Width.κ_wide_low hi)] at h
  exact h.mono (fun _ _ => (zRate_pos ..).le) (fun _ _ => zRate_le .wide _)

lemma dz_unit {f} (hf : ZR 1 f) (ht : t ∈ timeTile.dom)
    (h : ∀ y, ‖y - z‖ ≤ 1 → ‖f (t, y)‖ ≤ r) : ‖TrigonometricField.dz f (t, z)‖ ≤ r := by
  have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  have hh : f.RateAt Frame.ez 1 (t, z) r := by
    refine hf.promote (Panel.rate_z zero_lt_one) hx fun d hd _ => ?_
    rw [inv_one] at hd
    rw [show (t, z) + d • Frame.ez = (t, z + d) by
      change (t, z) + d • ((0, 1) : 𝓡 × 𝓡) = _
      ext <;> simp]
    exact h _ (by simpa using hd.le)
  exact hh.pd.val.trans (mul_one _).le

lemma dz_unit_sub {f} (hf : ZR 1 f) (ht : t ∈ timeTile.dom)
    (c : 𝓒) (h : ∀ y, ‖y - z‖ ≤ 1 → ‖f (t, y) - c‖ ≤ r) :
    ‖TrigonometricField.dz f (t, z)‖ ≤ r := by
  have hc : ZR 1 (TrigonometricField.const c) :=
    TrigonometricField.Rate.const (fun _ _ => zero_le_one) _
  have k := dz_unit (hf.sub hc) ht h
  rwa [TrigonometricField.dz, map_sub, TrigonometricField.pd_const, sub_zero] at k

lemma low_gz_at (hp : Macro w p) (hl : IsLow p) (ht : t ∈ timeTile.dom)
    (h : ∀ y, ‖y - z‖ ≤ 1 → ‖p i (t, y)‖ ≤ r) : ‖gz p i (t, z)‖ ≤ r := by
  have h0 := h z (by simp)
  by_cases hi : i.low
  · rw [gz_apply]
    split
    · rw [hi.cr_eq, one_smul]
      exact h0
    · exact dz_unit (low_unit hp hi) ht h
  rw [hl.gz i hi, TrigonometricField.zero_apply, norm_zero]
  exact (norm_nonneg _).trans h0

lemma low_gz (hp : Macro w p) (hl : IsLow p) : ‖gz p‖ ≤ ‖p‖ :=
  Packet.norm_le fun _ ⟨_, _⟩ hx => low_gz_at hp hl hx.1 fun _ _ =>
    norm_at_le ..

lemma start_mul (p : Skt) (i : Label) (x) :
    (startFactor * p) i x = (attack x) ^ 2 * p i x := by
  rw [startFactor, dc, Pack.single_mul_apply, sub_zero,
    TrigonometricField.mul_apply, TrigonometricField.pow_apply]

lemma norm_start_mul (p : Skt) (i : Label) (x) : ‖(startFactor * p) i x‖ ≤ ‖p i x‖ := by
  rw [start_mul]
  exact um_mul_left (by spend2 [norm_attack]) le_rfl

/-! ### Command bounds -/

section

variable [Capacity] {b : Partner trios}

lemma command_unit (hb : b ∈ trios.partnerBox w) (ht : t ∈ timeTile.dom)
    (h : ∀ y, ‖y - z‖ ≤ 1 → ‖(startFactor * variation (paint b)) i (t, y)‖ ≤ r) :
    ‖command b i (t, z)‖ ≤ r :=
  low_gz_at (macro_variation (paint_note hb)) (start_low.mul (variation_low _)) ht h

lemma command_size (hb : b ∈ trios.partnerBox w) :
    ‖command b‖ ≤ Real.exp (0.001 * Ex.g) := by
  refine (low_gz (macro_variation (paint_note hb)) (start_low.mul (variation_low _))).trans ?_
  spend2 [norm_start, norm_variation (Real.exp_pos _).le (paint_size hb)]

lemma command_asleep (hb : b ∈ trios.partnerBox w) (i) (x) (hx : x ∈ slab.dom)
    (h : Time.alpha x.1 = 0) : command b i x = 0 := by
  rcases x with ⟨t, z⟩
  refine norm_le_zero_iff.mp (command_unit hb hx.1 fun y _ => ?_)
  have ha : attack (t, y) = 0 :=
    (TrigonometricField.fst_apply Time.alpha (show (t, y) ∈ slab.dom from ⟨hx.1, trivial⟩)).trans h
  rw [start_mul, ha, sq, zero_mul, zero_mul, norm_zero]

lemma command_short (hb : b ∈ trios.partnerBox w) (i) (x) (hx : x ∈ slab.dom)
    (h : ‖W‖ < ‖x.2‖) : command b i x = 0 := by
  rcases x with ⟨t, z⟩
  refine norm_le_zero_iff.mp (command_unit hb hx.1 fun y hy => (norm_start_mul ..).trans ?_)
  change ‖W‖ < ‖z‖ at h
  have he : ‖W‖ < ‖y‖ := by
    rw [um_eq_of_near (hy.trans_lt (lt_trans (by tfast) h))]
    exact h
  have hv (j) : ‖paint b j (t, y)‖ ≤ 0 :=
    norm_le_zero_iff.mpr (paint_short b j (t, y) ⟨hx.1, trivial⟩ he)
  simpa using variation_at le_rfl hv i

lemma command_pointwise (hb : b ∈ trios.partnerBox w) (ht : t ∈ timeTile.dom) (hr : 0 ≤ r)
    (h : ∀ j, ‖b j t‖ ≤ Real.exp (-(Ex.g / 2)) * r) :
    ‖command b i (t, z)‖ ≤ r := by
  rcases le_total (Real.exp (0.001 * Ex.g)) r with hle | hle
  · exact (norm_at_le ..).trans ((command_size hb).trans hle)
  refine command_unit hb ht fun y _ => (norm_start_mul ..).trans ?_
  have hp (j) : ‖paint b j (t, y)‖ ≤ Real.exp (-(Ex.g / 2)) * r := by
    rw [paint, TrigonometricField.mul_apply, TrigonometricField.fst_apply _
      (show (t, y) ∈ slab.dom from ⟨ht, trivial⟩)]
    exact um_mul_right (h j) ((TrigonometricField.norm_apply_le ..).trans cut_paint.size)
  have hr' : 0 ≤ Real.exp (-(Ex.g / 2)) * r := by positivity
  have hc : Real.exp (-(Ex.g / 2)) * r ≤ ‖carrierAmp‖ :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans (by tfast)
  refine (variation_at hr' hp i).trans
    ((max_le (mul_le_mul_of_nonneg_right hc hr') le_rfl).trans ?_)
  rw [← mul_assoc, show ‖carrierAmp‖ * Real.exp (-(Ex.g / 2)) = 1 by tfast, one_mul]

lemma commanded {q} (hb : b ∈ trios.partnerBox .narrow)
    (hs : PartnerSmall b q) : Commanded q (command b) where
  «macro» := command_macro hb
  real := command_real b
  low := (command_low b).eq
  size := command_size hb
  pointwise t ht r hr hq _ _ :=
    command_pointwise hb ht ((Real.exp_pos _).le.trans hr) (hs t ht r hr hq)
  short := command_short hb
  asleep := command_asleep hb

end

/-! ### The axial probe as a real measurement -/

variable [Meters] {d : ℕ}

/-- Real part of the jet measurement. -/
def measured (l : ObsKey d) (t : 𝓡) : Skt →ₗ[𝓡] 𝓡 where
  toFun p := cre (readProbe l p t)
  map_add' p q := by rw [map_add, TrigonometricField.add_apply, map_add]
  map_smul' a p := by
    rw [ContinuousLinearMap.map_smul_of_tower, TrigonometricField.smul_apply, map_smul]; rfl

variable [MetersLaw] (l : ObsKey d)

omit [MetersLaw] in
lemma measured_apply (p) (t) : measured l t p = cre (readProbe l p t) := rfl

lemma norm_measured (t) (p) : ‖measured l t p‖ ≤ ‖p‖ :=
  (norm_cre_le _).trans ((TrigonometricField.norm_apply_le ..).trans (norm_readProbe_le ..))

lemma measured_both (t) (p) : measured l t (both p) = 2 * measured l t p := by
  rw [both, map_add, measured_apply _ (star p),
    readProbe_star, TrigonometricField.star_apply, cre_star,
    two_mul, measured_apply]

lemma measured_low (t) (hp : Macro w p) : measured l t p = measured l t (lowPart p) := by
  rw [measured_apply, measured_apply, readProbe_apply, readProbe_apply]
  exact congrArg cre (tsum_congr fun i => by
    by_cases hi : i.low
    · rw [band_pos _ _ hi]
    · rw [band_neg _ _ hi, map_zero, probe_high l _ hi (hp.z i)])

lemma measured_local (ht : t ∈ timeTile.dom) (hr : 0 ≤ r)
    (h : ∀ i z, ‖z‖ ≤ 1 → ‖p i (t, z)‖ ≤ r) : ‖measured l t p‖ ≤ r := by
  rw [measured_apply, readProbe_apply]
  exact (norm_cre_le _).trans (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr
    fun i => probe_local l _ ht (h i))

lemma measured_wave (ht : t ∈ timeTile.dom) (hp : On (· = i) p) (k : 𝓡) (c : 𝓒)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖p i (t, z) - wave (k * z) * c‖ ≤ r) :
    ‖measured l t p - cre (probeSym l (Label.m i) k * c)‖ ≤ r := by
  rw [measured_apply, readProbe_apply, tsum_eq_single i, ← map_sub]
  · exact (norm_cre_le _).trans (probe_approx l _ ht h)
  · intro j hj
    rw [hp j hj, map_zero, TrigonometricField.zero_apply]

lemma measured_cross {f} (hi : i.low) (ht : t ∈ timeTile.dom) (hf : ZR 1 f)
    (c : 𝓒) (hc : ∀ z, ‖z‖ ≤ 1 → f (t, z) = c) :
    measured l t (gz (tone i f)) =
      cre (c * ((if Label.m i = 0 then 1 else cI * Label.k i) *
        probeSym l (Label.m i) (Label.k i))) := by
  rw [mul_comm c, mul_comm _ (probeSym ..), mul_assoc, ← sub_eq_zero, ← norm_le_zero_iff]
  refine measured_wave l ht ((On.tone (p := (· = i)) rfl _).gz) _ _ fun z hz => ?_
  have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  have dz0 : TrigonometricField.dz f (t, z) = 0 := by
    refine norm_le_zero_iff.mp (dz_unit_sub hf ht c fun y hy => ?_)
    have hy' : ‖y‖ ≤ 1 := um_pass hy hz
    rw [hc y hy', sub_self, norm_zero]
  rw [gz_tone, norm_le_zero_iff, sub_eq_zero]
  split
  · rw [hi.cr_eq, one_smul, tone_apply _ _ hx, hc z hz, hi.ω_eq, neg_zero, zero_mul,
      zero_add, one_mul]
  · rw [dz_tone, tone_apply _ _ hx, hi.ω_eq, neg_zero,
      zero_mul, zero_add, TrigonometricField.add_apply,
      dz0, zero_add, TrigonometricField.smul_apply, hc z hz, smul_eq_mul]

variable [Capacity] {b : Partner trios}

lemma measured_linear (hb : b ∈ trios.partnerBox w)
    (ht : t ∈ timeTile.dom) (ht' : -emissionTimescale ≤ t) :
    measured l t (gz (startFactor * linear (paint b))) = trios.cross l (fun j => b j t) := by
  rw [linear, Finset.mul_sum, map_sum, map_sum, FrequencyGraph.cross]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, ContinuousLinearMap.map_smul_of_tower, map_smul, smul_eq_mul,
    mul_both _ _ start_real, gz_both, measured_both, startFactor, dc_mul_tone]
  have hz : ZR 1 (attack ^ 2 * star (paint b j)) := by
    have ha : ZR ‖rho‖ attack := ZR.fst _ (norm_nonneg _)
    rw [sq]
    exact ZR.relax ((ha.mul ha).mul (paint_note hb j).z.star) (norm_nonneg _) (by tfast)
  rw [measured_cross l (beat_low j) ht hz (star (b j t)), (beat_low j).k_eq, ← mul_assoc]
  · rfl
  · intro z hz
    have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
    rw [TrigonometricField.mul_apply, TrigonometricField.pow_apply,
      TrigonometricField.fst_apply _ hx, TrigonometricField.star_apply,
      paint_center b j _ hx (hz.trans_lt (by tfast))]
    change Time.alpha t ^ 2 * star (b j t) = _
    rw [Time.alpha_one ht ht', one_pow, one_mul]

/-- At the measurement times, self-beats are negligible for the
readout; linear partner beats give exactly the targeting matrix. -/
lemma measured_command (hb : b ∈ trios.partnerBox w)
    (ht : t ∈ timeTile.dom) (ht' : -emissionTimescale ≤ t) :
    ‖measured l t (command b) - trios.cross l (fun j => b j t)‖ ≤ Real.exp (-0.7 * Ex.g) := by
  rw [command, variation, mul_add, map_add, map_add, measured_linear l hb ht ht',
    add_sub_cancel_right]
  refine (norm_measured ..).trans ((low_gz (macro_self (paint_note hb))
    (start_low.mul (low_dc _))).trans ?_)
  have hs := norm_partnerSelf (paint_size hb)
  exact (um_mul_left norm_start ((norm_dc _).trans_le hs)).trans (by tfast)

end

/-! ## Using the low-mode rectification formula -/

section

variable {w : Width} {h : TrigonometricField slab} {f g : Skt}

variable [Capacity] [Backdrop] {b : Partner trios}

/-- Low-mode rectification, considered as a formula for a difference
`g - f`. Unlike the guard property, this is *global*. -/
def Formula (p : Skt) (h : TrigonometricField slab) (b : Partner trios) : Prop :=
  ‖lowRemainder p h (command b)‖ ≤ whisper

lemma expand (p h b) :
    emissionTimescale • lowPart p = lowRemainder p h (command b) +
      (gz pattern + dc keel + command b + dc h) := (sub_add_cancel ..).symm

lemma Formula.near (hr : Formula (g - f) h b) (i : Label) (x)
    (hf : i.low → ‖f i x‖ ≤ Real.exp (-1.001)) :
    ‖lowRemainder g h (command b) i x‖ ≤ whisper := by
  have hl : ‖lowPart f i x‖ ≤ Real.exp (-1.001) := by
    by_cases hi : i.low
    · rw [band_pos _ _ hi]
      exact hf hi
    rw [band_neg _ _ hi, TrigonometricField.zero_apply, norm_zero]
    exact Real.exp_nonneg _
  have he : lowRemainder g h (command b) = lowRemainder
    (g - f) h (command b) + emissionTimescale • lowPart f := by
    unfold lowRemainder
    change emissionTimescale • lowPart g - _ = emissionTimescale • lowPart (g - f) - _ + _
    rw [map_sub, smul_sub, sub_right_comm, sub_add_cancel]
  have hn := (norm_at_le _ i x).trans hr
  rw [he, Pack.add_apply, Pack.smul_apply,
    TrigonometricField.add_apply, TrigonometricField.smul_apply]
  spend2 [hn, hl]

lemma gz_pattern_size : ‖gz pattern‖ ≤ ‖J‖ ^ 2 :=
  (low_gz pattern_macro pattern_low).trans pattern_size

lemma gz_pattern_rates (w) : Macro w (gz pattern) :=
  pattern_macro.gz.widen

lemma keel_diff : ‖dc keel - plateLow‖ ≤ ‖J‖ ^ 2 := by
  rw [keel, dc_add, dc_smul, plateLow, add_sub_cancel_right, norm_dc, TrigonometricField.norm_fst]
  spend2 [Backdrop.gap_size, Time.norm_alpha]

lemma Formula.coarse (hr : Formula g h b) (hh : TailAt w h) (hb : b ∈ trios.partnerBox w) :
    ‖lowPart g - (U / 2) • dc (depth ^ 2)‖ ≤ pilotErr * ‖U‖ := by
  have h1 : ‖dc h‖ ≤ ‖J‖ := (norm_dc h).trans_le hh.size
  apply le_of_mul_le_mul_left _ (show 0 < ‖emissionTimescale‖ by tfast)
  rw [← norm_smul, smul_sub, smul_smul, ← mul_div_assoc, ← plateLow, expand g h b,
    add_sub_assoc, add_sub_right_comm, add_sub_right_comm _ (command b), add_sub_assoc]
  unfold Formula at hr
  spend2 [hr, gz_pattern_size, keel_diff, command_size hb, h1]

variable [Meters] [MetersLaw] [Shade] [BiasLaw]

lemma response_slow (hg : Macro w g) (l) : Cap.Slow w (response g l) := by
  rw [response, BiasLaw.formula]
  refine TrigonometricField.Rate.sub ((readProbe_rate _ hg).add ?_) ?_
  · split
    · have h : Cap.Slow w 1 := .one (fun _ _ => w.tRate_pos.le)
      exact h.smul_real _
    · exact TrigonometricField.Rate.zero
  · exact Cap.Slow.smul_real (readProbe_rate _ (gz_pattern_rates w)) _

lemma response_size (hg : ‖g‖ ≤ 1) : ‖response g‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
  rw [response, BiasLaw.formula]
  have h1 := (norm_readProbe_le l _).trans hg
  have h2 := (norm_readProbe_le l _).trans gz_pattern_size
  split <;> spend2 [h1, h2]

variable (l : ObsKey degree) {t : 𝓡}

lemma response_eq (hg : Macro w g) (t : 𝓡) :
    emissionTimescale * cre (response g l t) = measured l t
      (emissionTimescale • lowPart g - gz pattern) +
      if l.i = 2 ∧ l.k = 0 then emissionTimescale * U else 0 := by
  rw [map_sub, map_smul, ← measured_low _ _ hg, measured_apply, measured_apply,
      response, BiasLaw.formula, TrigonometricField.sub_apply,
        TrigonometricField.add_apply, TrigonometricField.smul_apply,
      map_sub, map_add, map_smul, smul_eq_mul, mul_sub, mul_add, mul_inv_cancel_left₀ (by tfast),
      add_sub_right_comm]
  split
  · rw [TrigonometricField.smul_apply, TrigonometricField.one_apply,
      map_smul, cre_one, smul_eq_mul, mul_one]
    rfl
  · rw [TrigonometricField.zero_apply, map_zero, mul_zero]; rfl

omit [Shade] [BiasLaw] in
lemma measured_keel (ht : t ∈ timeTile.dom) (ht' : -emissionTimescale ≤ t) :
    ‖measured l t (dc keel) +
      (if l.i = 2 ∧ l.k = 0 then emissionTimescale * U else 0)‖ ≤ whisper := by
  have h := measured_wave l ht (On.dc (p := (· = 0)) rfl keel) 0 ((emissionTimescale * U / 2) • 1)
    (r := whisper) (fun z hz => by
      rw [dc_apply, zero_mul, wave_zero, one_mul]
      exact keel_center ⟨ht, trivial⟩ ht' (hz.trans_lt (by tfast)))
  rw [map_zero, probeSym_zero] at h
  split <;> rename_i he
  · rwa [ite_eq_left he, neg_mul, two_mul, ← add_smul, add_halves, map_neg, sub_neg_eq_add,
      map_smul, cre_one, smul_eq_mul, mul_one] at h
  · rw [add_zero]
    rwa [ite_eq_right he, zero_mul, map_zero, sub_zero] at h

lemma response_error (hr : Formula (g - f) h b) (hh : TailAt w h)
    (hb : b ∈ trios.partnerBox w) (hf : Quiet f) (hg : Macro w g)
    (ht : t ∈ timeTile.dom) (ht' : -emissionTimescale ≤ t) :
    ‖emissionTimescale * cre (response g l t) - trios.cross l
      (fun i => b i t)‖ ≤ Real.exp (-0.7 * Ex.g) := by
  -- Localized quiet bound for low remainder and tail.
  have h1 : ‖measured l t (lowRemainder g h (command b))‖ ≤ whisper :=
    measured_local l ht (Real.exp_nonneg _) fun i z hz =>
      hr.near i (t, z) fun hi => hf i hi (t, z) ⟨ht, trivial⟩ hz
  have h2 : ‖measured l t (dc h)‖ ≤ whisper := by
    refine measured_local l ht (Real.exp_nonneg _) fun i z hz => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [dc_apply]
      exact hh.center _ ⟨ht, trivial⟩ (hz.trans (by tfast))
    · rw [dc_of_ne _ hi, TrigonometricField.zero_apply, norm_zero]
      exact Real.exp_nonneg _
  have alg (a b c d e r s : 𝓡) :
      a + (b + c + d + e) - b + r - s = a + e + (c + r) + (d - s) := by abel
  rw [response_eq l hg, expand g h b, map_sub, map_add, map_add, map_add, map_add, alg]
  spend2 [h1, h2, measured_keel l ht ht', measured_command l hb ht ht']

end

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
