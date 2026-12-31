module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Scheduling
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.SoundOfHarmonicTrack
import OAI.Analysis.AsymptoticField.Radial
import OAI.Analysis.AsymptoticField.ElemJet
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Playback clocks and contraction

We turn the disk program an integer number of periods, chosen so that
its length gains the prescribed power of the slot ratio. The duration
of the neck program is handed by the geometric construction.

Given the schedule we play the disk program backwards, then play
the neck program. This file constructs the composite harmonic track
and its radial contraction on the axis.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop.Loom

open Analysis.AsymptoticField Set Meridian
open Filter hiding join
open scoped FastCol Topology

variable [Scale]

/-! ## Lengths and schedules -/

section

/-- Target for the disk clock in log-gain units. -/
def diskEnd := gain * rounds

lemma gain_pos : 0 < gain := Long.log_base_pos

lemma gain_bounds : 1 ≼ₐ gain ∧ gain ≼ₐ 1 :=
  ⟨by ctrop [Long.log_base_lb], Long.log_base_lim⟩

lemma diskEnd_ge : target ≤ diskEnd :=
  (div_le_iff₀' gain_pos).mp (le_cceil _)

private lemma round_span : diskEnd < target + gain := by
  rw [diskEnd, ← lt_div_iff₀' gain_pos, add_div, div_self gain_pos.ne']
  exact cceil_lt_add_one _

private lemma target_one : 1 ≤ target := by
  simpa using (fixed_lt_clog_cpowN 1 (by norm_num [Ex.N] : 0 < Ex.N * 1.1)).le

lemma diskEnd_one : 1 ≤ diskEnd := target_one.trans diskEnd_ge

lemma diskEnd_clock : diskEnd ≼ₐ clogN := by
  ctrop [round_span, diskEnd_one, gain_bounds, av_clog_cpowN (Ex.N * 1.1)]

lemma rounds_stages : rounds ∈ Long.stages := by
  have e : rounds = diskEnd / gain := by
    rw [eq_div_iff gain_pos.ne', mul_comm]
    rfl
  refine ⟨⟨?_, ?_⟩, cceil_mem _⟩
  · change rounds ≼ₐ clogN
    ctrop [e, gain_bounds, diskEnd_clock]
  · rw [e]; exact div_nonneg (by linarith [diskEnd_one]) gain_pos.le

lemma rounds_reach : ‖Long.advance rounds‖ = scalePowerNorm 1.1 := by
  rw [← show ‖ns 1.1‖ = scalePowerNorm 1.1 from norm_cpowN _]
  have h : rounds ≼ₐ clogN := rounds_stages.1.1
  rw [eq_comm, norm_eq_iff_clog (cpowN_pos _) (Long.advance_pos h), Long.clog_advance h]
  show diskEnd - target ≺ₐ clogN
  ctrop [sub_nonneg.mpr diskEnd_ge, sub_lt_iff_lt_add'.mpr round_span, gain_bounds]

lemma norm_diskEnd : ‖cexp diskEnd‖ = scalePowerNorm 1.1 := rounds_reach

lemma norm_boundTime : ‖cexp boundTime‖ = Real.exp 1e102 := by
  rw [boundTime, ← av_clog_cpowN, cexp_clog (cpowN_pos _), norm_cpowN]

private lemma compare {a b} (ha : ExpOK a) (h : ‖cexp a‖ < ‖cexp b‖) : a ≤ b :=
  le_of_not_ge fun he => h.not_ge (norm_cexp_mono ha he)

lemma rounds_bound : rounds ≤ boundTime := by
  have k := exp_ok_of_arch diskEnd_clock
  apply le_trans (b := diskEnd + diskEnd) _ (compare (k.add k) ?_)
  · have := mul_le_mul_of_nonneg_right Long.log_base_lb (show 0 ≤ rounds from rounds_stages.1.2)
    unfold diskEnd gain
    linarith
  · rw [cexp_add k k]
    trop [norm_diskEnd, norm_boundTime]

variable [Params]

/-- Target value of the squared-coordinate at the center. -/
abbrev centerA := Slot.rStar ^ 2 / 2

lemma centerA_pos : 0 < centerA := half_pos (pow_pos Slot.rStar_pos _)

lemma centerA_small [FarApart] : centerA ≺ₚ 1 := by ctrop

/-- Scale condition on a neck duration. -/
structure Span (n : 𝓡) : Prop where
  clock : n ≼ₐ clogN
  scale : ‖cexp (-n)‖ = ‖centerA‖

variable {n : 𝓡}

lemma Span.neg (h : Span n) : ‖cexp n‖ = ‖centerA‖⁻¹ := by
  rw [← h.scale, cexp_neg (exp_ok_of_arch h.clock)
       (exp_ok_of_arch (by ctrop [h.clock])), norm_inv, inv_inv]

lemma Span.one [FarApart] (h : Span n) : 1 ≤ n := by
  apply compare (exp_ok_of_arch (by ctrop))
  conv_lhs => rw [← fixed_one, cexp_fixed, norm_fixed (Real.exp_pos _).ne']
  trop [h.neg]

lemma Span.bound [FarApart] (h : Span n) : n ≤ boundTime := by
  apply compare (exp_ok_of_arch h.clock)
  trop [h.neg, norm_boundTime]

variable [ChargingGeometry.Selected]

/-- Our schedule. -/
class Script where
  σ : ChargingGeometry.Schedule ChargingGeometry.grid
  kd : σ.kd = diskEnd
  span : Span σ.kn

export Script (σ)

lemma script [FarApart] [ChargingGeometry.ReadySlot] (h : Span n) :
    ∃ _ : Script, σ.kn = n := by
  have large : ChargingGeometry.grid.top <
    ‖cexp diskEnd‖ := by trop [ChargingGeometry.ReadySlot.top_eq, norm_diskEnd]
  exact ⟨⟨⟨_, _, diskEnd_one, h.one, diskEnd_clock, h.clock, large⟩, rfl, h⟩, rfl⟩

variable [Script]

/-- Disk clock in program units (number of periods). -/
def disk (t : 𝓡) := gain⁻¹ * σ.disk t

lemma disk_mem (t) : disk t ∈ Icc 0 rounds := by
  rw [disk, ← div_eq_inv_mul]
  have m := σ.disk_ok.mem t
  refine ⟨div_nonneg m.1 gain_pos.le, (div_le_iff₀' gain_pos).mpr ?_⟩
  exact m.2.trans_eq Script.kd

lemma disk_tame : ChargingGeometry.Tame rounds disk where
  duration := rounds_stages.1.1
  mem := disk_mem
  reg := (RegularOn.const _).mul σ.disk_ok.reg
  jet t := ((σ.disk_ok.jet t).const_smul gain⁻¹).mono (show _ ≼ₐ _ by ctrop [gain_bounds])

lemma disk_run (t) : disk t ∈ Long.run :=
  ⟨disk_tame.arch t, (disk_mem t).1⟩

lemma neck_run (t) : σ.neck t ∈ Long.run :=
  ⟨σ.neck_arch t, (σ.neck_ok.mem t).1⟩

lemma gain_disk (t) : gain * disk t = σ.disk t := by
  unfold disk
  field_simp [gain_pos.ne']

lemma disk_anti : Antitone disk := fun _ _ h =>
  mul_le_mul_of_nonneg_left (σ.disk_anti h) (inv_nonneg.mpr gain_pos.le)

/-! Pauses in the schedules -/
variable {t : 𝓡}

private lemma scale_hold {a} (h : σ.disk =ᶠ[𝓝 t] fun _ => a) :
    disk =ᶠ[𝓝 t] fun _ => gain⁻¹ * a :=
  h.mono fun _ hu => congrArg (gain⁻¹ * ·) hu

lemma scaled_pause (h : ChargingGeometry.join ≤ t) : disk =ᶠ[𝓝 t] fun _ => 0 := by
  simpa using scale_hold (σ.disk_pause h)

lemma disk_zero (h : ChargingGeometry.join ≤ t) : disk t = 0 := (scaled_pause h).eq_of_nhds

lemma neck_zero (h : t ≤ ChargingGeometry.join) : σ.neck t = 0 := (σ.neck_pause h).eq_of_nhds

lemma disk_entry : disk ChargingGeometry.entry = rounds := by
  rw [disk, (σ.hold_entry_of_le le_rfl).1.eq_of_nhds, Script.kd, diskEnd]
  field_simp [gain_pos.ne']

lemma neck_calm : σ.neck ChargingGeometry.calm = σ.kn := (σ.hold_calm_of_le le_rfl).2.eq_of_nhds

end

/-! ## One rescheduled program -/

section

/-- Time unit for commanding; the local duration gauge divided by
the 0.9 power of the log. -/
abbrev quantum (t) := ChargingGeometry.h t / crpow clogN 0.9

lemma quantum_pos (t) : 0 < quantum t := by ctrop [ChargingGeometry.h_pos t]
lemma norm_quantum (t) : ‖quantum t‖ = 1 := by simp [quantum, ChargingGeometry.norm_h, norm_crpow]

abbrev fine (t : 𝓡) : Set 𝓡 := VScale.arch.ball (quantum t)

lemma quantum_mem (t) : quantum t ∈ fine t :=
  (VScale.scalar (v := .arch)).mpr (VScale.refl .arch _)

abbrev rate (q : 𝓡 → 𝓡) := dirDerivWithin univ 1 q

lemma rate_pause {q : 𝓡 → 𝓡} {t a} (h : q =ᶠ[𝓝 t] fun _ => a) : rate q t = 0 := by
  rw [rate, dirDerivWithin_univ, h.fderiv_eq]
  simp

variable {b : ℕ}

/-- Actual harmonic commands: rate times nominal. -/
def tune (p : Avg.Program b) (q : 𝓡 → 𝓡) (t : 𝓡) :=
  rate q t • p.cmd (q t)

lemma tune_zero (p : Avg.Program b) {q : 𝓡 → 𝓡} {t} (h : rate q t = 0) : tune p q t = 0 := by
  rw [tune, h, zero_smul]

/-- A radial shrink factor on the axis. Its logarithmic derivative
is minus half the linear zonal coefficient. -/
def bore (p : Avg.Program b) (q : 𝓡 → 𝓡) (s : 𝓡) (t : 𝓡) :=
  (csqrt (p.d (q t) * cexp (s * q t)))⁻¹

variable {q : 𝓡 → 𝓡} {k : 𝓡}

lemma scalar_span {v : VScale} {a c B : 𝓡} {P : Set 𝓡}
    (hc : c ≠ 0) (hm : c ∈ P) (h : v.le (a / c) B) :
    VSpan v P B a :=
  (show (a / c) • c = a by simp [hc]) ▸ VSpan.smul h hm

variable (hq : ChargingGeometry.Tame k q)
include hq

lemma regular_rate : Regular (rate q) := hq.reg.cd uniqueDiffOn_univ _

/-- Clock in our steps costs inverse frequency, since
1/16 + 5/6 < 0.9. -/
lemma jet_clock (t) : VJetOffset .arch (fine t) q t ticks⁻¹ := by
  have j := (hq.jet t).shrink_ball (show ticks⁻¹ ≼ₐ 1 by ctrop [ticks_low])
  rw [mul_one] at j
  refine j.mono_set (fun d hd => (VScale.scalar (v := .arch)).mpr ?_)
  show d ≼ₐ _
  have h : d ≼ₐ quantum t := (VScale.scalar (v := .arch)).mp hd
  unfold ChargingGeometry.jump
  ctrop [h, ticks_high, ticks_pos]

lemma map_clock (t) :
    PositiveOrderJetBound (fine t) q t (Avg.steps ticks) :=
  (jet_clock hq t).map.mono (fun d hd => by
    have h : d ≼ₐ ticks⁻¹ := (VScale.scalar (v := .arch)).mp hd
    show d * ticks ≼ₐ _
    ctrop [h])

lemma sharp_clock (t) : JetBound {v | ‖v‖ ≤ 1} q t 1 := by
  have j := VJetOffset.sharp (hq.jet t)
  have e : ‖ChargingGeometry.jump⁻¹ * ChargingGeometry.h t‖ = 1 := by
    simp [ChargingGeometry.jump, ChargingGeometry.norm_h, norm_crpow]
  rw [e, norm_one] at j
  exact j.cjet (by ctrop (mode := fine) [hq.arch t])

variable {p : Avg.Program b} {M s} (hw : Avg.Works p ticks s M)
include hw

lemma regular_tune : Regular (tune p q) := (regular_rate hq).smul (hw.regular_cmd.after hq.reg)

omit hq in
lemma quiet_tune (t) : tune p q t 0 = 0 := by simp [tune, hw.const_cmd]

lemma jet_tune (t) :
    StandardScale.VJet .arch (fine t) (tune p q) t (quantum t)⁻¹ := by
  have h : VSpan .arch (fine t) (quantum t)⁻¹ 1 :=
    scalar_span (quantum_pos t).ne' (quantum_mem t) (by ctrop)
  exact (((jet_clock hq t).dirDerivWithin_span h).smul ((hw.bound_cmd _).comp (map_clock hq t))).mono
    (by ctrop)

/-! Bore -/

omit hq

lemma d_pos (t) : 0 < p.d t :=
  (hw.range_d t).1.trans_lt' (by norm_num)

lemma d_fat (t) : ‖p.d t‖ = 1 := by
  ctrop (mode := fine) [(hw.range_d t).1, (hw.range_d t).2]

variable (he : ∀ t, s * q t ≼ₐ clogN)
include he

omit hw in
lemma sq_pos (t) : 0 < cexp (s * q t) :=
  cexp_pos (exp_ok_of_arch (he t)) (exp_ok_of_arch (by ctrop [he t]))

lemma both_pos (t) : 0 < p.d (q t) * cexp (s * q t) :=
  mul_pos (d_pos hw _) (sq_pos he t)

lemma bore_pos (t) : 0 < bore p q s t :=
  inv_pos.mpr (csqrt_pos.mpr (both_pos hw he t))

lemma bore_eq (t) : bore p q s t ^ (-2 : ℤ) = p.d (q t) * cexp (s * q t) := by
  rw [bore, zpow_neg, zpow_ofNat, inv_pow, inv_inv, sq_csqrt (both_pos hw he t).le]

lemma bore_norm (t) : ‖bore p q s t‖ ^ 2 = ‖cexp (-(s * q t))‖ := by
  rw [cexp_neg (exp_ok_of_arch (he t)) (exp_ok_of_arch (by ctrop [he t]))]
  trop [congrArg norm (bore_eq hw he t), d_fat hw (q t)]

include hq

lemma regular_bore : Regular (bore p q s) := by
  have je := ((RegularOn.const s).mul hq.reg).cexp fun t _ => exp_ok_of_arch (he t)
  exact (((hw.regular_d.after hq.reg).mul je).csqrt (fun t _ => both_pos hw he t)).inv
    (fun t _ => (csqrt_pos.mpr (both_pos hw he t)).ne')

lemma jet_bore (hs : ‖s‖ ≤ 1) (t) :
    JetBound {d | ‖d‖ ≤ 1} (bore p q s) t ‖bore p q s t‖ := by
  have jd := VJet.sharp ((hw.bound_d _).comp (map_clock hq t))
  rw [norm_quantum, norm_one] at jd
  have je := ((JetBound.const s).mul (sharp_clock hq t)).cexp (exp_ok_of_arch (he t))
    (by simpa)
  have j := (jd.mul je).csqrt (both_pos hw he t) (by rw [norm_mul, d_fat hw])
  exact (j.inv (csqrt_pos.mpr (both_pos hw he t)).ne' le_rfl).mono (by rw [bore, norm_inv])

private lemma strain_bore (t) (i : Fin (b + 1)) (hi : i.val = 1) :
    logDeriv (bore p q s) t = -(tune p q t i) / 2 := by
  rw [tune, Pi.smul_apply, hw.linear_cmd _ _ hi, smul_eq_mul]
  have dq : HasDerivAt q (rate q t) t := by
    rw [rate, dirDerivWithin_univ]
    exact (hq.reg.atPoint (x := t)).diff.hasDerivAt
  have de := (hasDerivAt_cexp (exp_ok_of_arch (he t))).comp t (dq.const_mul s)
  have dd := hw.regular_d.atPoint.diff.hasDerivAt.comp t dq
  simp only [Function.comp_def] at dd de
  have e := logDeriv_fun_zpow ((regular_bore hq hw he).atPoint (x := t)).diff (-2)
  erw [funext (bore_eq hw he), logDeriv_mul t (d_pos hw (q t)).ne' (sq_pos he t).ne'
    dd.differentiableAt de.differentiableAt, logDeriv_apply, logDeriv_apply, dd.deriv, de.deriv,
    mul_div_cancel_left₀ _ (sq_pos he t).ne'] at e
  linear_combination e / 2

end

/-! ## The signed tempo and composite track -/
variable [Params] [ChargingGeometry.Selected] [Script]

section
variable [FarApart]

@[no_expose] local instance tempo : Tempo where
  play t := σ.neck t - disk t
  regular_play := σ.neck_ok.reg.sub disk_tame.reg
  jet_play t := (sharp_clock σ.neck_ok t).sub_same (sharp_clock disk_tame t)
  mono_play := fun _ _ h => sub_le_sub (σ.neck_mono h) (disk_anti h)
  bound_play t := by
    rw [abs_le]
    exact ⟨(neg_le_neg ((disk_mem t).2.trans rounds_bound)).trans
      (neg_le_sub_iff_le_add.mpr (by simpa using (σ.neck_ok.mem t).1)),
      (sub_le_self _ (disk_mem t).1).trans ((σ.neck_ok.mem t).2.trans Script.span.bound)⟩
  play_join := by rw [neck_zero le_rfl, disk_zero le_rfl, sub_zero]

lemma play_def (t) : play t = σ.neck t - disk t := by rfl

lemma beat_def (t) : beat t = rate σ.neck t - rate disk t :=
  (σ.neck_ok.reg.atPoint (x := t)).cdr.dirDerivWithin_sub (disk_tame.reg.atPoint (x := t)).cdr 1

end

variable [Score] [Session]
open Session

private lemma composite_jet (t) :
    StandardScale.VJet .arch (fine t) (fun t => tune dp disk t + tune np σ.neck t) t (quantum t)⁻¹ :=
  (jet_tune disk_tame dw.works t).add (jet_tune σ.neck_ok nw.works t)

lemma hold_zero {t a b} (h : σ.Hold t a b) : tune dp disk t + tune np σ.neck t = 0 := by
  rw [tune_zero _ (rate_pause (scale_hold h.1)), tune_zero _ (rate_pause h.2), add_zero]

@[no_expose] local instance track : Track where
  tone t := tune dp disk t + tune np σ.neck t
  regular_tone := (regular_tune disk_tame dw.works).add (regular_tune σ.neck_ok nw.works)
  jet_tone t := by simpa only [norm_inv, norm_quantum, inv_one] using VJet.sharp (composite_jet t)
  off_tone h := h.elim (fun k => hold_zero (σ.hold_entry_of_le k))
    (fun k => hold_zero (σ.hold_calm_of_le k))

lemma fine_track (t) : StandardScale.VJet .arch (fine t) tone t (quantum t)⁻¹ := composite_jet t

lemma tone_def (t) : tone t = tune dp disk t + tune np σ.neck t := by rfl

attribute [local instance] tempo

lemma playback [FarApart] : Playback where
  tone_disk h := by
    rw [tone_def, tune_zero np (rate_pause (σ.neck_pause h)), add_zero,
      beat_def, rate_pause (σ.neck_pause h), zero_sub, neg_neg,
      play_def, neck_zero h, zero_sub, neg_neg, tune]
  tone_neck h := by
    rw [tone_def, tune_zero dp (rate_pause (scaled_pause h)), zero_add,
      beat_def, rate_pause (scaled_pause h), sub_zero,
      play_def, disk_zero h, sub_zero, tune]

omit [Score] [Session] in
private lemma ed (t) : 0 * disk t ≼ₐ clogN := by ctrop

omit [Score] [Session] in
private lemma en (t) : 1 * σ.neck t ≼ₐ clogN := by rw [one_mul]; exact (neck_run t).1

private lemma composite_norm (t) :
    ‖bore dp disk 0 t * bore np σ.neck 1 t‖ ^ 2 = ‖cexp (-σ.neck t)‖ := by
  rw [norm_mul, mul_pow, bore_norm dw.works ed, bore_norm nw.works en]
  simp

@[no_expose] local instance shaft : Contraction where
  shrink t := bore dp disk 0 t * bore np σ.neck 1 t
  pos t := mul_pos (bore_pos dw.works ed t) (bore_pos nw.works en t)
  reg := (regular_bore disk_tame dw.works ed).mul (regular_bore σ.neck_ok nw.works en)
  jet t := ((jet_bore disk_tame dw.works ed (by simp) t).mul
    (jet_bore σ.neck_ok nw.works en (by simp) t)).mono (by rw [norm_mul])
  anti {s t} h := by
    have j : ExpOK (-σ.neck s) := exp_ok_of_arch (by ctrop [en s])
    trop [composite_norm s, composite_norm t, norm_cexp_mono j (neg_le_neg (σ.neck_mono h))]
  disk {t} h := by
    have e := composite_norm t
    rw [neck_zero h, neg_zero, cexp_zero] at e
    trop [e]
  terminal {t} h := by
    have e := composite_norm t
    rw [(σ.hold_calm_of_le h).2.eq_of_nhds,
      Script.span.scale] at e
    trop [e]

lemma shrink_norm (t) : ‖shrink t‖ ^ 2 = ‖cexp (-σ.neck t)‖ := composite_norm t

lemma strained [MovingLoop] [HarmTheory] [HarmCol]
    (h : ∀ p, ‖shrink p.1‖ ≤ ‖r p‖) : Strain := by
  refine strain_ok (fun t => ?_) (fun t => ?_) h
  · rw [tone_def, Pi.add_apply, quiet_tune dw.works, quiet_tune nw.works, add_zero]
  · rw [Chord.radial_origin dw.target.pos, tone_def, Pi.add_apply, neg_add, add_div,
      ← strain_bore disk_tame dw.works ed _ _ rfl,
      ← strain_bore σ.neck_ok nw.works en _ _ rfl]
    exact (logDeriv_mul t (bore_pos dw.works ed t).ne' (bore_pos nw.works en t).ne'
      (regular_bore disk_tame dw.works ed).atPoint.diff
      (regular_bore σ.neck_ok nw.works en).atPoint.diff).symm

end HarmonicTransfer.MovingLoop.Loom

end

end OAI.MathematicalPhysics.NavierStokes
