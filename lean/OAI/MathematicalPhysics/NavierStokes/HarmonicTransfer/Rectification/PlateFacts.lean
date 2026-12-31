module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationPlate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PrescribingKWaveAmplitudes

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic


open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open AsymptoticField
open scoped FastPack

section

variable [Scale]

/-! ## The plate window, ramping and mean contribution -/

section

open Packet Time

attribute [local spend_rule ↓] TrigonometricField.norm_fst

/-- Properties shared by the pilot envelope and the actual
plate envelope. -/
structure PlateShape (e : TrigonometricField slab) : Prop where
  real : star e = e
  size : ‖e‖ ≤ 1
  rates : WithRates .narrow e
  rate : ZR ‖L‖⁻¹ e
  window (x) : x ∈ slab.dom → x.1 < -(22 * emissionTimescale) → e x = 0
  short (x) : x ∈ slab.dom → ‖L‖ < ‖x.2‖ → e x = 0

lemma PlateShape.silent {e} (he : PlateShape e) (x) (hx : x ∈ slab.dom)
    (h : Early x.1) : e x = 0 :=
  he.window x hx (lt_of_not_ge fun h' =>
    not_early_neg_nat 22 (by simpa using h.mono h'))

lemma PlateShape.of_cut {u : TrigonometricField timeTile} (hr : star u = u)
    (hn : ‖u‖ ≤ 1) (hs : Cap.Slow .narrow u)
    (hw : ∀ t ∈ timeTile.dom, t < -(22 * emissionTimescale) → u t = 0) :
    PlateShape (TrigonometricField.fst u * cut L) where
  real := by rw [star_mul', star_fst, hr, plate_cut.real]
  size := by spend2 [hn, plate_cut.size]
  rates := (WithRates.fst hs).mul (plate_cut.rates .narrow (by tfast))
  rate := (ZR.fst _ (by positivity)).mul plate_cut.rate
  window x hx ht := by rw [TrigonometricField.mul_apply,
    TrigonometricField.fst_apply _ hx, hw _ hx.1 ht, zero_mul]
  short x hx hz := by rw [TrigonometricField.mul_apply, plate_cut.zero hx hz, mul_zero]

/-! ### Bare plate -/

abbrev taper := ramp (-(8 * emissionTimescale))

/-- Depth without the gap correction (for the pilot).
Static after plate ramp, for a simpler drift model. -/
def bare : TrigonometricField slab :=
  TrigonometricField.fst taper * cut L

lemma taper_slow : Cap.Slow .narrow taper :=
  Cap.Slow.of_macro _ (rate_ramp _)

lemma taper_off : ∀ t ∈ timeTile.dom, t < -(22 * emissionTimescale) → taper t = 0 := by
  intro t ht h
  apply ramp_zero ht (h.le.trans ?_)
  rw [le_sub_iff_add_le, ← neg_mul, ← neg_mul, div_eq_inv_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by tfast)

lemma taper_on {t} (ht : t ∈ timeTile.dom) (h : -6 * emissionTimescale ≤ t) : taper t = 1 := by
  apply ramp_one ht
  rw [← neg_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (-8 : 𝓡) ≤ -6) (by tfast)) h

lemma bare_shape : PlateShape bare :=
  PlateShape.of_cut (star_ramp _) (norm_ramp _) taper_slow taper_off

lemma bare_time : bare.Rate Frame.et (fun _ => ‖emissionTimescale‖⁻¹) :=
  (rate_t_fst (rate_ramp _)).mul
    (TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => by positivity) (dt_cut L))

open Filter Topology in
lemma bare_static {x} (hx : x ∈ slab.dom) (he : ¬ Era x.1) : TrigonometricField.dt bare x = 0 := by
  have h : bare =ᶠ[𝓝 x] cut L := by
    filter_upwards [slab.isOpen.mem_nhds hx,
      continuous_fst.continuousAt (isClosed_era.isOpen_compl.mem_nhds he)] with y hy h
    change ¬ Era y.1 at h
    change (TrigonometricField.fst taper * cut L : TrigonometricField slab) y = _
    rw [TrigonometricField.mul_apply, TrigonometricField.fst_apply _ hy, taper_on hy.1
      (le_of_not_gt fun h' => h (.of_le h'.le)), one_mul]
  suffices TrigonometricField.dt bare x = TrigonometricField.dt
    (cut L) x by rw [this, dt_cut, TrigonometricField.zero_apply]
  rw [TrigonometricField.dt, TrigonometricField.pd_apply _ _ hx, TrigonometricField.pd_apply _ _ hx]
  exact cds_congr_nhds h [_]

/-! ### Actual plate

Kept at the slightly reduced depth also during startup. -/

variable [Capacity] [Backdrop]

abbrev loss : TrigonometricField timeTile := (2 * emissionTimescale * U)⁻¹ • Backdrop.gap

lemma loss_real : star loss = loss := by rw [loss, star_smul, star_trivial, Backdrop.gap_real]

lemma loss_size : ‖loss‖ ≤ Real.exp (-0.13) := by
  rw [loss]
  spend2 [Backdrop.gap_size]

lemma fraction_real : star fraction = fraction := by
  rw [fraction, star_mul', star_ramp, star_sub, star_one, loss_real]

lemma fraction_size : ‖fraction‖ ≤ 1 := by
  rw [fraction]
  spend2 [norm_ramp, loss_size]

lemma fraction_rate : Cap.Slow .narrow fraction := by
  have h1 : Cap.Slow .narrow 1 := .one (fun _ _ => norm_nonneg _)
  exact taper_slow.mul (h1.sub (Backdrop.gap_slow.smul_real _))

lemma fraction_sub : ‖fraction - taper‖ ≤ Real.exp (-0.13) := by
  rw [fraction, mul_sub, mul_one, sub_right_comm,
    show ramp (-(8 * emissionTimescale)) = taper from rfl,
    sub_self, zero_sub]
  spend2 [norm_ramp, loss_size]

lemma depth_shape : PlateShape depth :=
  PlateShape.of_cut fraction_real fraction_size fraction_rate fun t ht h => by
    change (taper * (1 - loss)) t = _
    rw [TrigonometricField.mul_apply, taper_off t ht h, zero_mul]

lemma depth_sub : ‖depth - bare‖ ≤ Real.exp (-0.13) := by
  rw [depth, bare, ← sub_mul, ← map_sub]
  spend2 [fraction_sub, plate_cut.size]

/-! ### Keel -/

abbrev payment : TrigonometricField timeTile := (2⁻¹ : 𝓡) • (Time.alpha ^ 2 * Backdrop.gap)

lemma payment_slow : Cap.Slow .narrow payment := by
  rw [payment, sq]
  exact Cap.Slow.smul_real
    (((ResonanceTuning.slow_alpha _).mul (ResonanceTuning.slow_alpha _)).mul Backdrop.gap_slow) _

lemma keel_size : ‖keel‖ ≤ ‖emissionTimescale * U‖ := by
  rw [keel]
  spend2 [norm_alpha, Backdrop.gap_size, depth_shape.size]

lemma keel_rates : WithRates .narrow keel := by
  change WithRates _ (TrigonometricField.fst payment + (emissionTimescale * U / 2) • depth ^ 2)
  rw [sq]
  exact (WithRates.fst payment_slow).add ((depth_shape.rates.mul depth_shape.rates).smul _)

lemma keel_rate : ZR ‖L‖⁻¹ keel := by
  change ZR _ (TrigonometricField.fst payment + (emissionTimescale * U / 2) • depth ^ 2)
  rw [sq]
  exact (ZR.fst _ (by positivity)).add (rate_smul (depth_shape.rate.mul depth_shape.rate) _)

lemma keel_dz : ‖TrigonometricField.dz keel‖ ≤ whisper :=
  (keel_rate.dz (by tfast)).trans
    ((mul_le_mul_of_nonneg_right keel_size (by positivity)).trans (by tfast))

lemma payment_center {t} (ht : t ∈ timeTile.dom) (h : -emissionTimescale ≤ t) :
    payment t = (emissionTimescale * U / 2) • (loss t + loss t) := by
  rw [payment, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    TrigonometricField.pow_apply, alpha_one ht h,
    one_pow, one_mul, smul_add, ← add_smul, add_halves,
      loss, TrigonometricField.smul_apply, smul_smul]
  rw [mul_assoc (2 : 𝓡), mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by tfast), one_mul]

lemma depth_center {x} (hx : x ∈ slab.dom) (ht : -emissionTimescale ≤ x.1) (hz : ‖x.2‖ < ‖L‖) :
    depth x = 1 - loss x.1 := by
  have h : -6 * emissionTimescale ≤ x.1 := by
    refine le_trans ?_ ht
    rw [← neg_one_mul emissionTimescale]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by tfast)
  change (TrigonometricField.fst (taper * (1 - loss)) * cut L : TrigonometricField slab) x = _
  rw [TrigonometricField.mul_apply, plate_cut.one hx hz, mul_one,
    TrigonometricField.fst_apply _ hx, TrigonometricField.mul_apply,
    taper_on hx.1 h, one_mul, TrigonometricField.sub_apply, TrigonometricField.one_apply]

lemma keel_center {x} (hx : x ∈ slab.dom) (ht : -emissionTimescale ≤ x.1) (hz : ‖x.2‖ < ‖L‖) :
    ‖keel x - (emissionTimescale * U / 2) • (1 : 𝓒)‖ ≤ whisper := by
  change ‖(TrigonometricField.fst payment +
    (emissionTimescale * U / 2) • depth ^ 2 : TrigonometricField slab) x - _‖ ≤ _
  rw [TrigonometricField.add_apply, TrigonometricField.smul_apply,
    TrigonometricField.pow_apply, TrigonometricField.fst_apply _ hx, payment_center hx.1 ht,
    depth_center hx ht hz, ← smul_add, ← smul_sub,
    show ∀ v : 𝓒, v + v + (1 - v) ^ 2 - 1 = v ^ 2 from fun _ => by ring]
  spend2 [loss_size]

lemma payment_start :
    dc (TrigonometricField.fst payment) = startFactor *
      ((2⁻¹ : 𝓡) • dc (TrigonometricField.fst Backdrop.gap)) := by
  rw [startFactor, mul_smul_comm, ← dc_mul, ← dc_smul]
  rfl

lemma keel_add_pattern : dc keel + pattern = plateLow + startFactor * background := by
  rw [keel, dc_add, payment_start, dc_smul, pattern, centerpiece, mul_sub, plateLow]
  abel

end

/-! ## The plate pair -/

section

open Packet

/-! ### Packet support of the plate -/

def PlatePair (i : Label) : Prop := i = Label.plate ∨ i = -Label.plate

variable {i : Label}

section

omit [Scale]

lemma PlatePair.neg (hi : PlatePair i) : PlatePair (-i) := by
  rcases hi with rfl | rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

lemma PlatePair.axis (hi : PlatePair i) : Label.m i = 0 := by rcases hi with rfl | rfl <;> simp

lemma PlatePair.d (hi : PlatePair i) : Label.isD i := by rcases hi with rfl | rfl <;> simp

end

lemma PlatePair.cr (hi : PlatePair i) : Label.cr i = kd := by
  rw [Label.cr, ite_eq_right (fun h => hi.d.not_isK h.1), ite_eq_left ⟨hi.d, hi.axis⟩]

abbrev Paired := On PlatePair

variable {p : Skt}

lemma Paired.d (hp : Paired p) : On Label.isD p := hp.mono fun _ => PlatePair.d

lemma Paired.no_low (hp : Paired p) : lowPart p = 0 :=
  hp.disjoint fun _ h => h.d.not_low

lemma Paired.da (hp : Paired p) : da p = 0 := by
  refine Pack.ext fun i => ?_
  rw [da_apply, Pack.zero_apply]
  by_cases hi : PlatePair i
  · rw [Label.im_eq_zero.mpr hi.axis, zero_smul]
  · rw [hp i hi, smul_zero]

lemma Paired.gz_kd (hp : Paired p) : gz p = kd • p := by
  refine Pack.ext fun i => ?_
  rw [Pack.smul_apply]
  by_cases hi : PlatePair i
  · rw [gz_apply, ite_eq_left hi.axis, hi.cr, algebraMap_smul]
  · rw [hp.gz i hi, hp i hi, smul_zero]

/-! ### Height profile of any plate strength and shape -/

variable (c : 𝓡) (e f : TrigonometricField slab)

def ripple : Skt := c • both (tone Label.plate e)

lemma ripple_add : ripple c (e + f) = ripple c e + ripple c f := by
  unfold ripple
  rw [tone_add, both_add, smul_add]

lemma ripple_sub : ripple c (e - f) = ripple c e - ripple c f := by
  unfold ripple
  rw [tone_sub, both_sub, smul_sub]

lemma ripple_smul (r : 𝓡) : ripple c (r • e) = r • ripple c e := by
  unfold ripple
  rw [tone_smul, both_smul, smul_comm c r]

lemma ripple_pair : Paired (ripple c e) :=
  ((On.tone (show PlatePair Label.plate from .inl rfl) _).both (fun _ => PlatePair.neg)).smul _

lemma ripple_real : star (ripple c e) = ripple c e := by
  rw [ripple, star_smul, star_trivial, star_both]

lemma ripple_zero_of {x} (he : e x = 0) (i) : ripple c e i x = 0 := by
  have h := norm_both_tone Label.plate i e x
  rw [he, norm_zero, norm_le_zero_iff] at h
  rw [ripple, Pack.smul_apply, TrigonometricField.smul_apply, h, smul_zero]

lemma norm_ripple : ‖ripple c e‖ ≤ ‖c‖ * ‖e‖ := by
  rw [ripple, norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_both _).trans (norm_tone ..).le) (norm_nonneg _)

lemma ripple_dt : dt (ripple c e) =
    ripple c (TrigonometricField.dt e - (cI * (2 * (kd : 𝓒))) • e) := by
  unfold ripple
  rw [ContinuousLinearMap.map_smul_of_tower, dt_both, dt_tone, Label.ω_plate, map_mul, map_ofNat]

lemma ripple_dz : dz (ripple c e) = ripple c (TrigonometricField.dz e + (cI * kd) • e) := by
  unfold ripple
  rw [ContinuousLinearMap.map_smul_of_tower, dz_both, dz_tone, Label.k_plate]

lemma ripple_travel : dt (ripple c e) + (2 : 𝓡) • dz (ripple c e) =
    ripple c (TrigonometricField.dt e + (2 : 𝓡) • TrigonometricField.dz e) := by
  rw [ripple_dt, ripple_dz, ← ripple_smul, ← ripple_add,
    smul_add, mul_left_comm cI 2, mul_smul, two_smul (R := 𝓒), two_smul (R := 𝓡) ((cI * _) • _)]
  rw [← add_assoc, add_right_comm, sub_add_cancel]

lemma ripple_second : dz (dz (ripple c e)) + (kd ^ 2) • ripple c e =
    ripple c (TrigonometricField.dz (TrigonometricField.dz e) +
      (cI * kd) • TrigonometricField.dz e + (cI * kd) • TrigonometricField.dz e) := by
  rw [ripple_dz, ripple_dz, ← ripple_smul, ← ripple_add, map_add, map_smul,
    smul_add, smul_smul, ← sq, mul_pow, cI_sq, ← map_pow, neg_one_mul, neg_smul, algebraMap_smul,
    ← add_assoc _ _ (-_), add_assoc _ (-_), neg_add_cancel, add_zero]

namespace PlateShape
variable {e} (he : PlateShape e)
include he

lemma norm_wave : ‖ripple c e‖ ≤ ‖c‖ :=
  (norm_ripple c e).trans (mul_le_of_le_one_right (norm_nonneg _) he.size)

lemma dz_size : ‖TrigonometricField.dz e‖ ≤ ‖L‖⁻¹ :=
  (he.rate.dz (by tfast)).trans (mul_le_of_le_one_left (by positivity) he.size)

lemma travel : ‖dt (ripple c e) + (2 : 𝓡) • dz (ripple c e)‖ ≤ ‖c‖ * ‖L‖⁻¹ := by
  rw [ripple_travel]
  refine (norm_ripple ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have ht : ‖TrigonometricField.dt e‖ ≤ ‖sig‖ :=
    he.rates.t.dt.trans (mul_le_of_le_one_left (norm_nonneg _) he.size)
  spend2 [ht, he.dz_size]

lemma second :
    ‖dz (dz (ripple c e)) + (kd ^ 2) • ripple c e‖ ≤ ‖c‖ * (‖kd‖ * ‖L‖⁻¹) := by
  rw [ripple_second]
  refine (norm_ripple ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hzz : ‖TrigonometricField.dz (TrigonometricField.dz e)‖ ≤ ‖L‖⁻¹ * ‖L‖⁻¹ := by
    have hr : ZR ‖L‖⁻¹ (TrigonometricField.dz e) := he.rate.pd (Panel.rate_z (by tfast)) Frame.ez
    exact (hr.dz (by tfast)).trans (mul_le_mul_of_nonneg_right he.dz_size (by positivity))
  spend2 [hzz, he.dz_size]

lemma beat_wave : lowPart (ripple c e * ripple c e) = (2 * c ^ 2) • dc (e ^ 2) := by
  have hg : Grade TL.plate (tone Label.plate e) := by
    exact On.tone Label.tl_plate e
  have hn : TL.plate ≠ -TL.plate := fun h => (by decide : (1 : ℤ) ≠ -1) (congrArg Prod.snd h)
  rw [ripple, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, map_smul, hg.self hn, star_tone,
    tone_mul_tone, he.real, add_neg_cancel, tone_dc, ← sq, smul_smul, mul_comm _ (2 : 𝓡)]

lemma good_wave : Good .narrow (ripple c e) := by
  refine ⟨(macro_both (he.rates.tone Label.plate ?_)).smul c, ?_, ripple_real ..⟩
  · intro x hx hn
    have hz : ‖x.2‖ ≤ ‖L‖ := le_of_not_gt fun h => hn (he.short x hx h)
    rw [Label.k_plate, ← norm_mul]
    spend2 [hz]
  · intro i x hx h
    exact ripple_zero_of _ _ (he.silent x hx h) i

lemma rate_wave (i) : ZR ‖L‖⁻¹ (TrigonometricField.zenv .narrow i (ripple c e i)) := by
  rw [ripple, Pack.smul_apply, ContinuousLinearMap.map_smul_of_tower, both_tone,
    Pack.add_apply, map_add, he.real]
  have h := zrate_tone he.rate (fun _ _ => by positivity)
  exact rate_smul ((h _ i).add (h _ i)) _

lemma legal_wave (hc : ‖c‖ ≤ ‖Ad‖) : PlateB (ripple c e) where
  «macro» := (he.good_wave c).macro
  silent := (he.good_wave c).silent
  window i x hx hn := le_of_not_gt fun h => hn (ripple_zero_of _ _ (he.window x hx h) i)
  modes i hn := not_not.mp fun h => hn (ripple_pair c e i h)
  norm_le := (he.norm_wave c).trans hc
  rate := he.rate_wave c
  width i x hx hn := le_of_not_gt fun h => hn (ripple_zero_of _ _ (he.short x hx h) i)

end PlateShape

end

/-! ## Plate signal and velocity models -/

section

open Packet

/-! ### Size of the strength -/

lemma norm_strength : ‖strength‖ = Real.exp (Ex.Ad - Ex.kd / 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le, ← norm_pow, strength_sq, norm_div,
    norm_mul, weight_norm]
  tfast

lemma strength_le : ‖strength‖ ≤ ‖Ad‖ := norm_strength.trans_le (by tfast)

lemma weight_strength : weight * strength ^ 2 = U / 4 := by
  rw [strength_sq, ← div_div, mul_div_cancel₀ _ weight_pos.ne']

lemma weight_lt : weight < kd ^ 2 := by
  apply lt_of_not_ge
  intro h
  have le := AsymptoticField.norm_mono (sq_nonneg _) h
  rw [weight_norm] at le
  exact le.not_gt (by tfast)

attribute [local spend_rule] weight_norm norm_strength

/-! ### Pilot -/

/-- Low velocity coefficient: on-graph correction (radial Taylor),
plus response to converted bore flux. -/
abbrev lowCoeff : 𝓡 := (4 * kd ^ 2 - 4 * weight) * strength ^ 2

def waveLow (e : TrigonometricField slab) : TrigonometricField slab := lowCoeff • (e ^ 2)

/-- Leading high velocity for the pilot. -/
def pilotHigh : Skt := weight • ripple strength bare

/-- Effective drift coefficient: low velocity plus contribution of the
high velocity (phase speed 2). -/
abbrev driftRate : 𝓡 := lowCoeff + (weight * strength) ^ 2

def pilotDrift : TrigonometricField slab := driftRate • (bare * bare)

lemma driftRate_nonneg : 0 ≤ driftRate :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left weight_lt.le (by norm_num))) (sq_nonneg _)) (sq_nonneg _)

lemma bare_nonneg (x) : 0 ≤ cre ((bare * bare) x) := by
  have h : star (bare x) = bare x := by rw [← TrigonometricField.star_apply, bare_shape.real]
  rw [TrigonometricField.mul_apply, cre_mul, AsymptoticField.star_eq_iff.mp h, mul_zero, sub_zero]
  exact mul_self_nonneg _

lemma pilot_beat :
    lowPart (ripple (weight * strength) bare * ripple (weight * strength) bare) =
    2 * (dc pilotDrift - dc (waveLow bare)) := by
  rw [bare_shape.beat_wave, pilotDrift, driftRate, add_smul, waveLow, ← sq bare,
    dc_add, add_sub_cancel_left, dc_smul, mul_smul,
    two_smul, two_mul]

lemma pilot : Pilot pilotDrift (waveLow bare) pilotHigh := by
  rw [pilotDrift, pilotHigh, ripple, smul_smul]
  change Pilot _ _ (ripple (weight * strength) bare)
  exact {
    d_real := by rw [star_smul, star_mul', bare_shape.real, star_trivial]
    d_emissionTimescale := rate_smul (bare_time.mul bare_time) _
    d_static := by
      intro x hx h
      rw [ContinuousLinearMap.map_smul_of_tower, TrigonometricField.pd_mul,
        TrigonometricField.smul_apply, TrigonometricField.add_apply,
        TrigonometricField.mul_apply, TrigonometricField.mul_apply,
          bare_static hx h, zero_mul, mul_zero, add_zero, smul_zero]
    d_z := rate_smul (bare_shape.rates.z.mul bare_shape.rates.z) _
    d_zL := rate_smul (bare_shape.rate.mul bare_shape.rate) _
    d_nonneg := by
      intro x _
      rw [TrigonometricField.smul_apply, map_smul, smul_eq_mul]
      exact mul_nonneg driftRate_nonneg (bare_nonneg x)
    d_silent := fun x hx h => by
      rw [TrigonometricField.smul_apply, TrigonometricField.mul_apply,
        bare_shape.silent x hx h, zero_mul, smul_zero]
    d_far := fun x hx h => by
      have hL : ‖L‖ < ‖x.2‖ := lt_trans (by tfast) h
      rw [TrigonometricField.smul_apply, TrigonometricField.mul_apply,
        bare_shape.short x hx hL, zero_mul, smul_zero]
    d_bound := by
      rw [driftRate, lowCoeff]; spend2 [bare_shape.size]
    h_good := bare_shape.good_wave _
    h_low := (ripple_pair _ _).no_low
    h_bound := (bare_shape.norm_wave _).trans (by spend2)
    h_travel := by
      rw [two_mul, ← two_smul 𝓡]
      refine (bare_shape.travel _).trans ?_
      rw [norm_mul, weight_norm, norm_strength]
      tfast
    drift := pilot_beat
  }

/-! ### Height and plate primitive -/

variable [Capacity] [Backdrop]

section

lemma height_pair : Paired height := ripple_pair strength depth

lemma height_good : Good .narrow height := depth_shape.good_wave _

lemma height_rate (i) : ZR ‖L‖⁻¹ (TrigonometricField.zenv .narrow i (height i)) :=
  depth_shape.rate_wave _ _

lemma plateHigh_pair : Paired plateHigh := height_pair.smul _

lemma plateHigh_good : Good .narrow plateHigh := height_good.smul _

lemma plateHigh_rate (i) : ZR ‖L‖⁻¹ (TrigonometricField.zenv .narrow i (plateHigh i)) := by
  rw [plateHigh, Pack.smul_apply, ContinuousLinearMap.map_smul_of_tower]
  exact rate_smul (height_rate _) _

lemma plateHigh_red : red plateHigh = -((2 : 𝓡) • dz height) := by
  rw [plateHigh, neg_smul, mul_smul, ← height_pair.gz_kd, map_neg,
    ContinuousLinearMap.map_smul_of_tower, red_gz]

lemma beat_height : lowPart (height * height) = (2 * strength ^ 2) • dc (depth ^ 2) :=
  depth_shape.beat_wave _

end

lemma height_legal : PlateB (-height) := by
  rw [height, ← neg_smul]
  exact depth_shape.legal_wave _ ((norm_neg _).trans_le strength_le)

lemma height_size : ‖height‖ ≤ ‖Ad‖ :=
  (depth_shape.norm_wave _).trans strength_le

lemma plateHigh_size : ‖plateHigh‖ ≤ ‖Ad‖ * ‖kd‖ := by
  rw [plateHigh]
  spend2 [height_size]

lemma height_kin : ‖red plateHigh - dt height‖ ≤ ‖Ad‖ * ‖L‖⁻¹ := by
  rw [norm_sub_rev, plateHigh_red, sub_neg_eq_add]
  exact (depth_shape.travel _).trans (mul_le_mul_of_nonneg_right strength_le (by positivity))

lemma plateHigh_dz :
    ‖dz (red plateHigh) - (2 * kd ^ 2) • height‖ ≤ ‖Ad‖ * (‖kd‖ * ‖L‖⁻¹) := by
  rw [plateHigh_red, map_neg, ContinuousLinearMap.map_smul_of_tower,
    mul_smul, norm_sub_rev, sub_neg_eq_add, add_comm, ← smul_add, norm_smul,
    norm_ofNat_col, one_mul]
  exact (depth_shape.second _).trans (mul_le_mul_of_nonneg_right strength_le (by positivity))

/-! ### Beat identities for converted flux and on-graph correction -/

lemma beat_axial : emissionTimescale • lowPart (height * (weight • height)) = plateLow := by
  rw [mul_smul_comm, map_smul, beat_height, smul_smul weight, mul_left_comm weight,
    weight_strength, smul_smul, plateLow]
  rw [show emissionTimescale * (2 * (U / 4)) = emissionTimescale * U / 2 by ring]

/-- Velocity identity. The second term is the flat-wall velocity from
the plate low flux (freezing at zero). -/
lemma beat_radial : lowPart (height * ((2 * kd ^ 2) • height)) -
    U • dc (depth ^ 2) = dc (waveLow depth) := by
  rw [mul_smul_comm, map_smul, beat_height, smul_smul,
    ← sub_smul, waveLow, dc_smul, lowCoeff]
  rw [sub_mul (4 * _), mul_assoc 4 weight, weight_strength]
  congr 1
  ring

/-! ### Using pilot on the concrete plate -/

lemma pilot_high : ‖weight • height - pilotHigh‖ ≤ pilotErr * ‖Ad‖ := by
  rw [pilotHigh, show height = ripple strength depth by rfl, ← smul_sub, ← ripple_sub]
  rw [norm_smul, weight_norm]
  refine (mul_le_mul_of_nonneg_left (norm_ripple ..) (norm_nonneg _)).trans ?_
  rw [norm_strength]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left depth_sub
    (by positivity)) (norm_nonneg _)).trans ?_
  tfast

lemma pilot_low : ‖waveLow depth - waveLow bare‖ ≤ pilotErr * ‖U‖ := by
  rw [waveLow, waveLow, ← smul_sub, sq_sub_sq, lowCoeff]
  spend2 [depth_sub, depth_shape.size, bare_shape.size]

end

/-! ## Plate prescription with pilot -/

/-- Further properties besides admissibility of the grating (`PlateLaw`).
Kept separate as they also depend on backdrop data. -/
class PrecisePlate [Capacity] [Backdrop] [Plate] : Prop where
  data : Plate.data = height
  pilot : Pilot Plate.drift Plate.low Plate.high
  high : ‖weight • height - Plate.high‖ ≤ pilotErr * ‖Ad‖
  low : ‖waveLow depth - Plate.low‖ ≤ pilotErr * ‖U‖

end

theorem makePlate :
    WStep (Backdrop) (Plate PrecisePlate : PlateLaw) := by
  filter_upwards
  intros
  let inst : Plate := ⟨height, pilotHigh, waveLow bare, pilotDrift⟩
  exact ⟨inst, ⟨rfl, pilot, pilot_high, pilot_low⟩, ⟨height_legal, height_good.real⟩⟩

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
