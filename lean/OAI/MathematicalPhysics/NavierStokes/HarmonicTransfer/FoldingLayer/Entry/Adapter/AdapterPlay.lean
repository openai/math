module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Note
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayingChargingSolverWithReserves
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Band
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingTone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Hours
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Extracting film profiles from the charging solver

Take solver fields on (virtual) strips. The adapter will use them
at `ChargingGeometry.entry`. On the angular lift one has very small differences
from a common reference. For density we need **relative** differences,
even after sampling at the solution-dependent angle. Then show all
needed spatial symbol bounds, including *relative* jets of density.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Entry.Adapter
open Analysis.AsymptoticField Set Filter Topology LayerCharging ThroughLayer
open scoped FastPack

/-! ## Sampling the charging solver -/

-- We use ambient assumptions ensuring the charging solution.

section
variable [Scale]
/-- Distance small relative to either side. -/
private structure Approx (δ : ℝ) (x y : 𝓒) : Prop where
  pos : 0 < δ
  lt : δ < 1
  le : ‖x - y‖ ≤ δ * ‖y‖

variable {δ : ℝ} {x y z a b : 𝓒}

private theorem Approx.norm (h : Approx δ x y) : ‖x‖ = ‖y‖ := by
  trop [h.pos, h.lt, h.le]

private theorem Approx.symm (h : Approx δ x y) : Approx δ y x :=
  ⟨h.pos, h.lt, by rw [norm_sub_rev, h.norm]; exact h.le⟩

private theorem Approx.trans (h : Approx δ x y) (k : Approx δ y z) : Approx δ x z :=
  ⟨h.pos, h.lt, by rw [← sub_add_sub_cancel x y z]; trop [h.le, k.le, k.norm, h.pos]⟩

private theorem Approx.mul (h : Approx δ x y) (k : Approx δ a b) : Approx δ (x * a) (y * b) := by
  refine ⟨h.pos, h.lt, ?_⟩
  rw [← sub_add_sub_cancel _ (x * b), ← mul_sub, ← sub_mul]
  trop [h.le, k.le, h.norm, h.pos]

end

variable [Scale] [Params] [FarApart] [Capacity]

omit [FarApart] in
theorem prompt_zero : Prompt.OK 0 :=
  ⟨Match.Slow.ok_zero, (Cap.signal_box _ (Real.exp_pos _).le).zero, Match.Kick.ok_zero⟩

/-- We work on the whole request set. -/
abbrev Live := Request.OK

omit [FarApart] in
lemma live_zero : Live 0 :=
  prompt_zero.request (σ := 0) (by trop)

lemma Live.fits {r} (hr : Live r) : ‖r.stress‖ ≤ presetCost :=
  hr.stress.trans (by trop)

wvariable TuneOK HarpOK PedalLaw EngineLaw

/-- Playing the solver. -/
def load (r : Request) : Load := preset (Harp.note r).gr r.stress

def take (r) := perform (load r)
abbrev reel (r) := (take r).reel

omit [Engine] [BankJump] [EngineLaw] in
lemma Live.connected {r} (hr : Live r) : LayerCharging.Connected (load r) :=
  preset_connected hr.note.gr hr.fits

lemma Live.lit {r} (hr : Live r) : Lit false false (load r) (bank (load r)) (take r) :=
  perform_lit hr.connected.valid

omit [Engine] [BankJump] [EngineLaw] in
lemma Live.actual {r} (hr : Live r) : Actual (load r) :=
  preset_actual hr.note.gr hr.near hr.fits

omit [Engine] [BankJump] [EngineLaw] in
lemma disc_load {r : 𝓡 → Request} (hd : Disc r) (hr : ∀ z, ‖z‖ < 1 → Live (r z)) :
    Disc (fun z => load (r z)) :=
  preset_disc (Harp.rig_note hd hr).snd hd.snd.snd
    (fun z h => (hr z h).note.gr) (fun z h => (hr z h).fits)

lemma disc_take {r : 𝓡 → Request} (hd : Disc r) (hr : ∀ z, ‖z‖ < 1 → Live (r z)) :
    Log.Disc (fun z => take (r z)) :=
  perform_disc (disc_load hd hr) fun z h => (hr z h).lit.valid

wvariable EngineSpec Finale MovingLoop.Room SkylineLaw Choir.Law

section
variable (r : Request) (b : Block) (i : Strip)

/-- Profile input. -/
abbrev pop := (load r).2 b i

abbrev phi := (reel r b i).note.phase
abbrev k := (reel r b i).note.k

abbrev phase := (dial b i).phase (phi r b i)
abbrev alpha := (dial b i).angle (phi r b i)

abbrev Y := (reel r b i).y
abbrev U := (reel r b i).note.u
abbrev D := (reel r b i).note.D

/-- Sampling: substitute the oscillation angle determined by phase. -/
abbrev hear := (dial b i).sample (phi r b i)

/-- Echo readout on actual angle. -/
def glimpse (f : Echo) (x : PlainPt) : 𝓡 :=
  cre (Packet.eval x 0 (hear r b i f))

abbrev offset := glimpse r b i (Y r b i)
abbrev momentum := glimpse r b i (U r b i)
abbrev density := glimpse r b i (D r b i)

omit [TuneOK] [HarpOK] [Protocol] [Score] [MovingLoop] [PedalLaw]
  [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma reg_glimpse (f) : RegularOn (glimpse r b i f) plain.dom :=
  (Packet.angle 0 (hear r b i f)).reg.cre

end

namespace Live
variable {r : Request} (hr : Live r) (b : Block) (i : Strip)
include hr

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma report :
    Report false b i (pop r b i) (take r).cal (reel r b i).co (reel r b i).note :=
  hr.lit.report b i

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law]

lemma work :
    Reel.Work false false (load r) (bank (load r)) (take r) b i (reel r b i) :=
  hr.lit.work b i

lemma clear_Y : ClearEcho false (dial b i) (Y r b i) :=
  (hr.work b i).spot.y_ok.toClearEcho

lemma clear_U : ClearEcho false (dial b i) (U r b i) :=
  (hr.work b i).price.u.toClearEcho

lemma clear_D : ClearEcho false (dial b i) (D r b i) :=
  (hr.work b i).price.D.toClearEcho

end

section

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [MovingLoop.Room] [SkylineLaw] [Choir.Law]

lemma clear_k : Clear false (dial b i).qRate (k r b i) :=
  (hr.report b i).blank.k_clear

lemma norm_k : ‖k r b i‖ ≤ 1 :=
  (hr.report b i).blank.k_bound

lemma norm_phi : ‖phi r b i‖ ≤ scalePowerNorm 3 :=
  (hr.report b i).sync.norm

lemma clear_phi : Clear false (dial b i).qRate (phi r b i) :=
  (hr.report b i).sync.clear

end

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] [Engine] [BankJump] [EngineLaw] in
lemma firm : Firm (dial b i) (pop r b i) :=
  hr.actual b i

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma positive : Positive (dial b i) (D r b i) :=
  (hr.report b i).positive (hr.firm b i)

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma glimpse_eq (f) {x} (hx : x ∈ plain.dom) :
    glimpse r b i f x = cre (Packet.eval (x, alpha r b i x) 0 f) := by
  rw [glimpse, Packet.eval_at_zero, Packet.eval_at_zero, hear,
    Dial.sample_apply _ (hr.norm_phi b i) _ hx]

section

omit [MovingLoop.Room] [SkylineLaw] [Choir.Law]

lemma density_pos {x} (hx : x ∈ plain.dom) : 0 < density r b i x := by
  rw [density, hr.glimpse_eq b i _ hx]
  exact (hr.positive b i).eval_pos (hr.clear_D b i).real (echo_mem hx _) _

lemma density_norm {x} (hx : x ∈ plain.dom) :
    ‖density r b i x‖ = ‖D r b i 0 (x, alpha r b i x)‖ := by
  rw [density, hr.glimpse_eq b i _ hx, Packet.eval_real_norm (hr.clear_D b i).real]
  exact (hr.positive b i).eval_norm (echo_mem hx _) _

lemma density_lower {x} (hx : x ∈ plain.dom) :
    ‖toll‖ ≤ ‖density r b i x‖ := by
  rw [hr.density_norm b i hx]
  exact le_trans (by trop) ((hr.positive b i).lower (echo_mem hx _))

end

/-! Tiny absolute changes from the zero request. -/

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law]

lemma k_sub : ‖k r b i - k 0 b i‖ ≤ scalePowerNorm (-4000) := by
  exact (hr.connected.diff live_zero.connected
    (f := fun l => ((perform l).reel b i).note.k)
    (fun _ hp hm => ((perform_disc hp hm).reel b i).note.k)
    (fun _ hv => ((perform_lit hv).work b i).price.k_le)).trans_eq (mul_one _)

lemma phi_sub : ‖phi r b i - phi 0 b i‖ ≤ scalePowerNorm (-3997) :=
  hr.connected.phase_sub live_zero.connected b i

lemma alpha_sub {x} (hx : x ∈ plain.dom) :
    ‖alpha r b i x - alpha 0 b i x‖ ≤ scalePowerNorm (-3997) := by
  unfold alpha Dial.angle
  rw [Dial.norm_alpha_sub _ hx.2, Dial.phase, Dial.phase,
    add_sub_add_left_eq_sub, ← map_sub, ← TrigonometricField.sub_apply]
  exact (norm_cre_le _).trans ((TrigonometricField.norm_apply_le ..).trans (hr.phi_sub b i))

end

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
lemma yi_sub : ‖(take r).yi - (take 0).yi‖ ≤ scalePowerNorm (-4000) := by
  refine (hr.connected.diff live_zero.connected
    (f := fun l => (perform l).yi)
    (fun _ hp hm => (perform_disc hp hm).offer.fst.fst)
    ?_).trans_eq (mul_one _)
  intro _ hv
  refine TrigonometricField.norm_le (fun p hp => ((perform_lit hv).anchor.yi_le p hp).trans ?_)
  trop [MovingLoop.Room.r_upper p]

end Live

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma Live.periodic_glimpse {r} (hr : Live r) {b i f} (hf : ClearEcho false (dial b i) f) :
    Function.Periodic (glimpse r b i f) Frame.ez := by
  intro x
  have h : Packet.ev (x + Frame.ez) (hear r b i f) = Packet.ev x (hear r b i f) :=
    Pack.ext (fun l => hf.period_sample (hr.norm_phi b i) (hr.clear_phi b i).period l x)
  rw [glimpse, glimpse, Packet.eval_at_zero, Packet.eval_at_zero, h]

omit [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma disc_glimpse {r : 𝓡 → Request} (hd : Disc r) (hr : ∀ z, ‖z‖ < 1 → Live (r z))
    (b i) {f : 𝓡 → Echo} (hf : Disc f) (x) :
    Disc (fun z => glimpse (r z) b i (f z) x) := by
  have hh : Disc (fun z => hear (r z) b i (f z)) := by
    refine (dial b i).disc_sample (((disc_take hd hr).reel b i).note.phase) hf
      (fun z hz => (hr z hz).norm_phi b i) (fun z hz => ?_)
    exact ((hr z hz).connected.phase_sub (hr 0 (by simp)).connected b i).trans (by trop)
  let L : Sound →L[𝓒] 𝓒 := ⟨(Packet.eval x 0).toLinearMap, Packet.continuous_eval x 0⟩
  exact hh.map (cre.comp (L.restrictScalars 𝓡))

/-! ### Relative comparison of densities

At fixed angle:
* off angular support compare to nominal;
* on support use the main-term formula and strict relative
  closeness of population plus pedestal (`Budget`).

Then rotate a tiny amount using local analyticity.
-/

structure Budget (δ : ℝ) : Prop where
  lo : scalePowerNorm (-0.1) ≤ δ
  hi : δ < 1
  close {r} : Live r → ∀ b i, ClosePop δ (pop r b i) (pop 0 b i)

omit [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma exists_budget : ∃ δ, Budget δ := by
  obtain ⟨δ, hδ, h⟩ := preset_relative
  refine ⟨_, le_max_left _ δ, max_lt (by trop) hδ,
    fun hr b i x hx l => ?_⟩
  exact (h hr.note.gr hr.near hr.fits
    live_zero.note.gr live_zero.near live_zero.fits b i x hx l).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

omit [TuneOK] [HarpOK] [Protocol] [Score] [MovingLoop] [Choir] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma Budget.pos {δ} (h : Budget δ) : 0 < δ :=
  (Real.exp_pos _).trans_le h.lo

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma eval_call {x} (hx : x ∈ drum.dom) (f : Plain) :
    Packet.eval x 0 (call f) = f x.1 := by
  rw [Packet.eval_at_zero, call_apply _ hx, Pack.embed_eq, Pack.total_single]

namespace Relative

/-- Density and population at independent angle. -/
private abbrev width (r b i) (x : EchoPt) := Packet.eval x 0 (D r b i)
private abbrev base (r b i) (x : EchoPt) := Packet.eval x 0 (pop r b i) + ↑(ns (-20000))

variable {δ : ℝ} {r : Request} {b : Block} {i : Strip} {x : EchoPt}

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma norm_width (hr : Live r) (hx : x ∈ drum.dom) :
    ‖width r b i x‖ = ‖D r b i 0 x‖ :=
  (hr.positive b i).eval_norm hx _

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma off (hr : Live r) (hd : Budget δ) (hx : x ∈ drum.dom)
    (hx' : x.1.2 ∉ (dial b i).ang) :
    Approx δ (width r b i x) (Mallet.nominal b i x.1) := by
  apply Approx.symm
  rw [width, Packet.eval_at_zero, (hr.report b i).D_off hx.1 hx', Pack.embed_eq, Pack.total_single]
  refine ⟨hd.pos, hd.hi, ?_⟩
  rw [norm_sub_rev]
  exact ((hr.report b i).verified.low_rel hx.1).trans
    (mul_le_mul_of_nonneg_right (by trop [hd.lo]) (norm_nonneg _))

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] [Engine] [BankJump] [EngineLaw] in
private lemma norm_base (hr : Live r) (hx : x ∈ drum.dom) :
    ‖base r b i x‖ = ‖pedestal (pop r b i) x‖ := by
  have p := hr.firm b i
  have n := (cpowN_pos _).trans_le (p.lower hx)
  have hp := (norm_pos_iff.mpr n.ne').trans_le (norm_cre_le _)
  have s : ‖base r b i x - pedestal (pop r b i) x‖ < ‖pedestal (pop r b i) x‖ := by
    rw [base, pedestal, add_sub_add_right_eq_sub]
    exact Packet.eval_other hp (fun _ => p.lt hx) 0
  trop [s]

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] [Engine] [BankJump] [EngineLaw] in
private lemma close_base (hr : Live r) (hd : Budget δ) (hx : x ∈ drum.dom) :
    Approx δ (base r b i x) (base 0 b i x) := by
  refine ⟨hd.pos, hd.hi, ?_⟩
  rw [norm_base live_zero hx, base, base, add_sub_add_right_eq_sub, ← map_sub]
  exact Packet.eval_bound (hd.close hr b i x hx)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma close_cal (hr : Live r) (hd : Budget δ) :
    Approx δ (take r).cal 1 := by
  refine ⟨hd.pos, hd.hi, ?_⟩
  have e := hr.lit.anchor.cal_sub
  simp only [norm_one, mul_one]
  rw [← map_one (algebraMap 𝓡 𝓒), ← map_sub]
  trop [e, hd.lo]

omit [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma close_k (hr : Live r) (hd : Budget δ) {y} (hy : y ∈ plain.dom) :
    Approx δ (k r b i y) (k 0 b i y) := by
  refine ⟨hd.pos, hd.hi, ?_⟩
  have l : scalePowerNorm (-4) ≤ ‖k 0 b i y‖ := (live_zero.report b i).blank.k_lower hy
  rw [← TrigonometricField.sub_apply]
  exact ((TrigonometricField.norm_apply_le ..).trans (hr.k_sub b i)).trans (by trop [l, hd.lo])

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [MovingLoop.Room] in
private lemma err_day (hr : Live r) (hx : x ∈ drum.dom) (ha : x.1.2 ∈ (dial b i).ang) :
    ‖width r b i x - (take r).cal ^ 2 * (k r b i x.1 * base r b i x)‖ ≤ scalePowerNorm (-65000) := by
  have h := hr.report b i
  have z : ‖Packet.eval x 0 ((reel r b i).note.rem (take r).cal (pop r b i))‖ ≤
    scalePowerNorm (-65000) :=
    Packet.eval_bound (fun l => (h.rem hx.1).val l x.2)
  rw [Note.rem, map_sub, map_add, AlgHom.map_smul_of_tower, map_mul,
    eval_call hx, eval_call hx, h.blank.low_day hx.1 (SkylineLaw.gate_day (ang_gate ha)),
    Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, mul_assoc,
    mul_comm ((algebraMap 𝓡 𝓒) (ns _)), ← mul_add, ← mul_add, add_comm] at z
  exact z

omit [MovingLoop.Room] in
private lemma bright (hr : Live r) (hd : Budget δ) (hx : x ∈ drum.dom)
    (ha : x.1.2 ∈ (dial b i).ang) :
    Approx δ (width r b i x) (k 0 b i x.1 * base 0 b i x) := by
  have g := close_cal hr hd
  have m := (close_k (b := b) (i := i) hr hd hx.1).mul (close_base (b := b) (i := i) hr hd hx)
  have h := (g.mul g).mul m
  rw [← sq, one_mul, one_mul] at h
  refine Approx.trans ?_ h
  apply Approx.symm
  refine ⟨hd.pos, hd.hi, ?_⟩
  rw [norm_sub_rev, norm_width hr hx]
  exact (err_day hr hx ha).trans (by trop [(hr.positive b i).lower hx, hd.lo])

omit [MovingLoop.Room] in
private lemma fixed (hr : Live r) (hd : Budget δ) (hx : x ∈ drum.dom) :
    Approx δ (width r b i x) (width 0 b i x) := by
  by_cases ha : x.1.2 ∈ (dial b i).ang
  · exact (bright hr hd hx ha).trans (bright live_zero hd hx ha).symm
  · exact (off hr hd hx ha).trans (off live_zero hd hx ha).symm

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
/-- Rotation within one stability ball. -/
private lemma rotate_bd (hr : Live r) {y} (hy : y ∈ plain.dom) {s t}
    (ht : ‖t - s‖ < scalePowerNorm (-10)) :
    ‖width r b i (y, t)‖ = ‖width r b i (y, s)‖ := by
  rw [norm_width hr (echo_mem hy _), norm_width hr (echo_mem hy _)]
  symm
  apply (hr.positive b i).stable (echo_mem hy _) (echo_mem hy _)
  refine ⟨plainNear_self hy (dial b i).one_le_qRate, ht.trans_le ?_⟩
  trop [(dial b i).rate_le y.2 s, (dial b i).one_le_rate y.2 s]

omit [TuneOK] [HarpOK] [Protocol] [Score] [MovingLoop] [Choir] [PedalLaw]
  [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma rig {y} (hy : y ∈ plain.dom) (s) :
    RigOn (fun t => width r b i (y, t)) (Metric.ball s (scalePowerNorm (-10))) := by
  let f := Packet.angle 0 (D r b i)
  apply rigOn_ball_of_cjet (A := ‖f‖) (Real.exp_pos _)
  · exact f.reg.comp ((RegularOn.const y).prod .id) (fun _ _ => echo_mem hy _)
  intro t _
  exact (f.jet (echo_mem hy t)).comp (f := fun t => (y, t))
    ((PositiveOrderJetBound.const y (mem_of_mem_nhds plain.cap_mem)).prod
      (PositiveOrderJetBound.id (mem_of_mem_nhds axisTile.cap_mem) Subset.rfl))

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma rotate (hr : Live r) (hd : Budget δ) {y} (hy : y ∈ plain.dom)
    {s t} (ht : ‖t - s‖ ≤ scalePowerNorm (-3997)) :
    Approx δ (width r b i (y, t)) (width r b i (y, s)) := by
  refine ⟨hd.pos, hd.hi, (rig hy s).norm_sub_le ?_ hd.pos hd.hi ?_⟩
  · exact fun _ hz => (rotate_bd hr hy (by rwa [Metric.mem_ball, dist_eq_norm] at hz)).le
  intro u hu
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  trop [hu, ht, hd.lo]

end Relative

open Relative in
omit [MovingLoop.Room] in
theorem Live.density_diff {r} (hr : Live r) {δ} (hd : Budget δ) (b i) {x} (hx : x ∈ plain.dom) :
    ‖density r b i x - density 0 b i x‖ ≤ δ * ‖density 0 b i x‖ := by
  have h := rotate (b := b) (i := i) hr hd hx (hr.alpha_sub b i hx)
  have c := (h.trans (fixed hr hd (echo_mem hx _))).le
  rw [norm_width live_zero (echo_mem hx _)] at c
  rw [live_zero.density_norm b i hx, density, density,
    hr.glimpse_eq b i _ hx, live_zero.glimpse_eq b i _ hx, ← map_sub]
  exact (norm_cre_le _).trans c

/-!
## Spatial symbols at entry

The loop is long, momentum diluted; the through density can vary
enormously in relative size. Need symbolic bounds on horizontal
arclength scale one, and positive (tiny) through scale.

Arclength derivatives of phase enjoy dilution as well. It suffices
even at the raw frequency cost of the angular profiles. This lets us
sample without paying for oscillations.
-/

abbrev Now (x : PlainPt) : Prop := Frame.t x = ChargingGeometry.entry
abbrev Tight (b : Block) (i : Strip) :
    Prop := AxisymmetricTransport.banked b i ∨ AxisymmetricTransport.padded b i

section
variable (b : Block) (i : Strip)

abbrev cap := plainCap false (dial b i).qRate
abbrev gate := Skyline.gate b i

/-- Target radius for the angle: reciprocal of our sharp budget for
carrier frequencies on fine strips, one otherwise. -/
abbrev scopeα := if Tight b i then ‖K / Slot.rStar‖⁻¹ else 1

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma lower : scalePowerNorm (-2) ≤ scopeα b i := by unfold scopeα; split <;> trop

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma scopeα_pos : 0 < scopeα b i := (Real.exp_pos _).trans_le (lower b i)

abbrev qv : PlainPt := (0, 1)
abbrev box (A : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ A}

/-- Working cap in strip variables. -/
abbrev lanes (x : PlainPt) : Set PlainPt :=
  (({0} ×ˢ box ‖MovingLoop.g (point x)‖⁻¹) ×ˢ {0}) ×ˢ box (scalePowerNorm (-10))

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma zero_lanes (x) : 0 ∈ lanes x :=
  ⟨⟨⟨rfl, norm_zero.trans_le (by positivity)⟩, rfl⟩, norm_zero.trans_le (Real.exp_pos _).le⟩

omit [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] in
private lemma qRate_le : (dial b i).qRate ≤ scalePowerNorm 0.01 :=
  (pitch b i).qRate_le.trans (by trop)

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [PedalLaw] [Engine]
  [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
lemma zero_cap {x} (hx : x ∈ plain.dom) : 0 ∈ cap b i x :=
  plain_cap_sub hx (dial b i).one_le_qRate (dial b i).qRate_le plain.zero_mem_cap

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] in
lemma lanes_sub {x} (hx : x ∈ plain.dom) : lanes x ⊆ cap b i x := by
  have c : scalePowerNorm (-10) ≤
    (dial b i).qRate⁻¹ := by trop [qRate_le b i, (dial b i).one_le_qRate]
  rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨rfl, h⟩, rfl⟩, v⟩
  have z := zero_cap b i hx
  exact ⟨⟨⟨z.1.1.1, h⟩, z.1.2⟩, le_trans v c⟩

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma lanes_id (x) : PositiveOrderJetBound (lanes x) id x (lanes x) :=
  PositiveOrderJetBound.id (zero_lanes x) Subset.rfl

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma jet_mask (x : PlainPt) {f} (hf : SkyMask f) :
    JetBound (lanes x) (fun y => f y.2) x 1 :=
  ((hf.cjet x.2).mono (hf.norm_le _)).comp
    ((lanes_id x).snd.mono (fun _ hv => le_trans hv (show scalePowerNorm (-10) ≤ 1 by trop)))

end

/-! ### Dilution -/

variable {r : Request} {b : Block} {i : Strip} {x : PlainPt}

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [Choir] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
private lemma long {y} (hx : x ∈ plain.dom) (hn : Now x)
    (h : horizNear false (point x) (point y)) :
    ‖MovingLoop.len (Frame.t (y : PlainPt))‖ = scalePowerNorm 1.1 := by
  rw [MovingLoop.norm_len_eq (t := Frame.t x)
    (h.1.trans_le (inv_le_one_of_one_le₀ (tempo_one_le hx.1.1.1))), hn, MovingLoop.Room.len_entry]

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [MovingLoop.Room] [Choir.Law] in
/-- Dilution of the phase slope on fine strips. -/
private lemma diluted (hr : Live r) (hx : x ∈ plain.dom)
    (hl : ‖MovingLoop.len (Frame.t x)‖ = scalePowerNorm 1.1)
      (hg : gate b i x.2 ≠ 0) :
    ‖k r b i x‖ ≤ scopeα b i := by
  by_cases h : Tight b i
  swap
  · rw [scopeα, ite_eq_right h]
    exact (TrigonometricField.norm_apply_le ..).trans (hr.norm_k b i)

  have d := (SkylineLaw.gate_day hg).trans_ne one_ne_zero
  have safe := SkylineLaw.wideDay_safe hx.2 ((SkylineLaw.day_wide hx.2 d).trans_ne one_ne_zero)
  have s := ChargingGeometry.Ray.beam (p := point x) safe (hours_band.subset hx.1.1.1)
  have j : ‖ChargingGeometry.Ray.J (lab b i x.2) (point x)‖ ≤ scopeα b i := by
    have u : ‖Slot.vStar‖ ≤ ‖lab b i x.2‖ := by
      rcases h with m | m
      · rw [SkylineLaw.lab_main m hx.2]
      · rw [SkylineLaw.lab_fast m hx.2]
        trop
    have e := s.size_P
    rw [hl, s.norm_P] at e
    rw [scopeα, ite_eq_left h]
    trop [e, u]
  trop [j, (hr.report b i).blank.k_close hx (.inl d)]

omit [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [Choir.Law] in
private lemma gate_near (h : gate b i x.2 ≠ 0) {q} (hc : ‖q - x.2‖ < 1) :
    gate b i q ≠ 0 :=
  mt ((SkylineLaw.gate_mask b i).zero_iff hc).mp h

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [MovingLoop] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind]
  [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma near_q (x : PlainPt) : ∀ᶠ y in 𝓝 x, ‖y.2 - x.2‖ < 1 := by
  simp only [← dist_eq_norm]
  exact continuous_snd.continuousAt (Metric.ball_mem_nhds _ zero_lt_one)

omit [Meter] [Play] [Riff] [EngineSpec] in
private lemma slope_jet (hr : Live r) (hx : x ∈ plain.dom) (hn : Now x) (hg : gate b i x.2 ≠ 0) :
    JetBound (lanes x) (k r b i) x (scopeα b i) := by
  have d := (dial b i).one_le_qRate
  refine ((hr.clear_k b i).jet d hx ?_).mono_set (lanes_sub b i hx)
  intro y hy c
  exact diluted hr hy (long hx hn c.1.1)
    (gate_near hg (c.2.trans_le (inv_le_one_of_one_le₀ d)))

/-! ### Phase jets

For an arclength derivative, use the phase-slope identity and
dilution of the slope. Through derivatives on our cap are cheap
without this gain.
-/

omit [TuneOK] [HarpOK] [Protocol] [Score] [MovingLoop] [PedalLaw]
  [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma phase_fderiv (b i) (hx : x ∈ plain.dom) (v) :
    fderiv 𝓡 (phase r b i) x v =
      (dial b i).period * Frame.z v +
        cre (TrigonometricField.pd v (phi r b i) x) := by
  let L : PlainPt →L[𝓡] 𝓡 := (dial b i).period • Frame.z
  rw [TrigonometricField.pd_apply _ _ hx, ← dirDerivWithin_univ]
  exact ((HasRegularDerivAlongAt.id.clm L).add ((((phi r b i).jet hx).reg.cdat v).clm cre)).eqn

omit [Meter] [Play] [Riff] [EngineSpec] [SkylineLaw] [Choir.Law] in
private lemma phase_long (hr : Live r) (hx : x ∈ plain.dom) (h : gate b i x.2 ≠ 0) :
    fderiv 𝓡 (phase r b i) x Frame.ez =
      MovingLoop.g (point x) * cre (k r b i x) := by
  apply (inv_mul_eq_iff_eq_mul₀ (MovingLoop.g_pos _).ne').mp
  rw [phase_fderiv b i hx, Frame.z_ez, mul_one, mul_add, add_comm,
    ← (hr.report b i).sync.slope hx h, map_add, map_smul,
    stride_apply, TrigonometricField.mul_apply, invG_apply hx, cOfReal_apply, ← Algebra.smul_def,
    map_smul, cre_ofReal, smul_eq_mul (dial b i).period,
    mul_comm (MovingLoop.g (point x))⁻¹ (dial b i).period]
  rfl

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma g_jet (x) :
    JetBound (lanes x) (MovingLoop.g ∘ point) x ‖MovingLoop.g (point x)‖ := by
  refine (MovingLoop.jet_g _).comp ((lanes_id x).fst.fst.mono ?_)
  rintro ⟨_, _⟩ ⟨rfl, h⟩
  exact ⟨norm_zero.trans_le zero_le_one, h⟩

omit [Meter] [Play] [Riff] [EngineSpec] [SkylineLaw] in
private lemma q_jet (hr : Live r) (b i) (hx : x ∈ plain.dom) :
    JetBound (lanes x) (dqP (phi r b i)) x (scalePowerNorm 4) := by
  have d := (dial b i).one_le_qRate
  have f := hr.clear_phi b i
  refine ((f.dqP d).jet d hx (fun y hy _ => ?_)).mono_set (lanes_sub b i hx)
  exact (f.dqP_bound d hy (fun _ _ _ => TrigonometricField.norm_apply_le ..)).trans
    (by trop [hr.norm_phi b i, d, qRate_le b i])

omit [Meter] [Play] [Riff] [EngineSpec] in
private lemma phase_jet (hr : Live r) (hx : x ∈ plain.dom) (hn : Now x) (hg : gate b i x.2 ≠ 0) :
    PositiveOrderJetBound (lanes x) (phase r b i) x (box (scopeα b i)) := by
  suffices h : ∀ v ∈ lanes x, JetBound (lanes x)
    (dirDerivWithin univ v (phase r b i)) x (scopeα b i) from
    .of_dirDerivWithin (((dial b i).reg_phase _).regAt (plain.isOpen.mem_nhds hx))
      (fun _ hv => (h _ hv).bound)
  rintro ⟨⟨⟨_, z⟩, _⟩, q⟩ ⟨⟨⟨rfl, hz⟩, rfl⟩, hq⟩
  change ‖z‖ ≤ _ at hz
  change ‖q‖ ≤ _ at hq
  have j := (g_jet x).mul (slope_jet hr hx hn hg).cre
  refine ((((JetBound.const z).smul j).add
    ((JetBound.const q).smul (q_jet hr b i hx).cre)).mono (by trop [hz, hq, lower b i])).congr ?_
  filter_upwards [plain.isOpen.mem_nhds hx, near_q x] with y hy hq
  have e : (((0, z), 0), q) = z • Frame.ez + q • qv := by
    simp [Frame.ez, qv, Prod.smul_mk]
  rw [dirDerivWithin_univ, e, map_add, map_smul, map_smul, phase_long hr hy (gate_near hg hq),
    phase_fderiv b i hy, show Frame.z qv = 0 from rfl, mul_zero, zero_add]
  rfl

omit [Meter] [Play] [Riff] [EngineSpec] in
private lemma alpha_jet (hr : Live r) (hx : x ∈ plain.dom) (hn : Now x)
    (ha : x.2 ∈ (dial b i).ang) :
    PositiveOrderJetBound (lanes x) (alpha r b i) x (box (scopeα b i)) := by
  refine ((dial b i).map_alpha hx.2 (phase r b i x) (r := scalePowerNorm (-10)) (scopeα_pos b i)
    (by trop) (by trop) (by trop [lower b i]) ?_).comp
    (f := fun y : PlainPt => (y.2, phase r b i y))
    ((lanes_id x).snd.prod (phase_jet hr hx hn (ang_gate ha))) (fun _ ha _ hb => um_add ha hb)
  unfold scopeα
  split
  · exact le_max_of_le_left (by trop)
  next h =>
    rw [((pitch b i).bare h).rate_one, inv_one]
    exact le_max_right ..

/-!
### Sampling

Now compose with the raw jets. Apply to density, momentum and graph
increments relative to the inner bank. We also record one-variable
symbols on the inner bank and for jump at the outer bank.
-/

private abbrev audio (f : Echo) (p : EchoPt) : 𝓡 :=
  cre (Packet.eval p 0 f)

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] in
private lemma audio_jet {f} (hf : ClearEcho false (dial b i) f)
    {p : EchoPt} (hp : p ∈ drum.dom) {A}
    (h : ∀ q ∈ drum.dom, (dial b i).Close p q → ∀ j, ‖f j q‖ ≤ A) :
    JetBound (cap b i p.1 ×ˢ box (scopeα b i)) (audio f) p A := by
  change JetBound _ (fun q => cre (Packet.angle 0 f q)) p A
  rw [Packet.angle_zero]
  refine JetBound.cre (TrigonometricField.jet_of_hasSum f.summable.hasSum hp (fun j => ?_))
  have t := hf.tone j
  have z := t.jet hp (fun _ hx hn _ ha => h _ (echo_mem hx _) ⟨hn, ha⟩ j)
  unfold scopeα
  split
  · exact Dial.raw_jet hp z
  next g =>
    have l := (pitch b i).bare g
    rw [t.unspin_eq_of_bare l, Dial.cap, l.rate_one] at z
    simpa only [inv_one] using z

omit [Meter] [Play] [Riff] [EngineSpec] in
private lemma Live.jet_glimpse (hr : Live r) (hx : x ∈ plain.dom) (hn : Now x)
    {f} (hf : ClearEcho false (dial b i) f) {A}
    (h : ∀ q ∈ drum.dom, (dial b i).Close (x, alpha r b i x) q → ∀ j, ‖f j q‖ ≤ A) :
    JetBound (lanes x) (glimpse r b i f) x A := by
  have j := audio_jet hf (echo_mem hx _) h
  have c := (lanes_id x).mono (lanes_sub b i hx)
  by_cases g : x.2 ∈ (dial b i).ang
  · apply (j.comp (f := fun y => (y, alpha r b i y)) (c.prod (alpha_jet hr hx hn g))).congr
    filter_upwards [plain.isOpen.mem_nhds hx] with y hy
    exact hr.glimpse_eq b i f hy
  -- freeze angle on this germ
  have z : 0 ∈ box (scopeα b i) := norm_zero.trans_le (scopeα_pos b i).le
  apply (j.comp (f := fun y => (y, alpha r b i x)) (c.prod (.const _ z))).congr
  filter_upwards [(dial b i).eventually_off hx g] with y ⟨hy, gy⟩
  rw [hr.glimpse_eq b i f hy, audio, Packet.eval_at_zero, Packet.eval_at_zero]
  rw [show Packet.ev (y, alpha r b i y) f = Packet.ev (y, alpha r b i x) f from
    Pack.ext (fun l => hf.flat hy gy l _ _)]

lemma Live.jet_density (hr : Live r) (b i) (hx : x ∈ plain.dom) (hn : Now x) :
    JetBound (lanes x) (density r b i) x ‖density r b i x‖ := by
  apply hr.jet_glimpse hx hn (hr.clear_D b i)
  intro q hq h j
  rw [hr.density_norm b i hx, (hr.positive b i).stable (echo_mem hx _) hq h]
  by_cases g : j = 0
  · rw [g]
  exact ((hr.positive b i).lt hq g).le

lemma Live.jet_momentum (hr : Live r) (b i) (hx : x ∈ plain.dom) (hn : Now x) :
    JetBound (lanes x) (momentum r b i) x 1 := by
  apply hr.jet_glimpse hx hn (hr.clear_U b i)
  intro q hq h j
  have t := hr.report b i
  have e := t.err hq.1
  have c : ‖(reel r b i).note.ub q.1‖ ≤ 1 := by
    apply (t.blank.ub_dilute hq.1).trans
    rw [long hx hn h.1.1.1]
    trop [SkylineLaw.lab_norm_le b i hq.1.2]
  have z := (e.mono (show scalePowerNorm (-90000) ≤ 1 by trop)).add (.call hq.1 c)
  rw [Note.err, sub_add_cancel] at z
  exact z.val j q.2

/-! ### Area costs relative to the inner bank -/

abbrev spineAt (p : SkinPt) := cre ((take 0).yi p)

omit [Params] [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol]
  [Score] [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma weight_now {p : SkinPt} (h : p.1 = ChargingGeometry.entry) :
    MovingLoop.weight p = ‖gg p.2‖⁻¹ := by
  cases p with | mk t z =>
    change t = _ at h
    subst t
    exact ite_eq_left ChargingGeometry.entry_lt_join.le

omit [FarApart] [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [Choir]
  [PedalLaw] [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
private lemma g_cap (z) : 0 < ‖gg z‖ ∧ ‖gg z‖ ≤ scalePowerNorm 2.1 :=
  ⟨norm_pos_iff.mpr (MovingLoop.g_pos _).ne', MovingLoop.Room.g_upper _⟩

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
private lemma Live.at_inc (hr : Live r) (b i) (hx : x ∈ plain.dom) (hn : Now x)
    {y} (hy : y ∈ plain.dom) (h : horizNear false (point x) (point y)) :
    (dial b i).At (Y r b i - sing (take 0).yi) y (readout (point x).2 (-2.9)) := by
  have t := (hr.work b i).costs _ hy
  have a := t.y_inc
  rw [h.weight_eq hx.1.1, weight_now (p := point x) hn] at a
  obtain ⟨l, u⟩ := g_cap (point x).2
  rw [← sub_add_sub_cancel _ (sing (take r).yi), ← map_sub]
  refine (Token.add (a.mono (by trop [l])) (.sing hy a.nonneg ?_)).at_small (by trop)
  exact ((TrigonometricField.norm_apply_le ..).trans hr.yi_sub).trans (by trop [l, u])

lemma Live.jet_offset (hr : Live r) (b i) (hx : x ∈ plain.dom) (hn : Now x) :
    JetBound (lanes x) (fun y => offset r b i y - spineAt (point y)) x
      (readout (point x).2 (-2.9)) := by
  refine (hr.jet_glimpse hx hn ((hr.clear_Y b i).sub
    (Voice.sing live_zero.lit.anchor.inner.y_ok).toClearEcho)
    (fun _ hq h j => (hr.at_inc b i hx hn hq.1 h.1.1.1).val j _)).congr ?_
  filter_upwards [plain.isOpen.mem_nhds hx] with y hy
  rw [offset, hr.glimpse_eq b i _ hy, hr.glimpse_eq b i _ hy, map_sub, spineAt, map_sub,
    sing_def, eval_call (echo_mem hy _), fromSkin_apply _ hy]

/-! ### One-variable symbols -/

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma skin_now (z) : (ChargingGeometry.entry, z) ∈ skin.dom := by
  rw [← hours_lo]
  exact ⟨hours.Icc_dom ⟨le_rfl, hours.lo_le⟩, trivial⟩

abbrev coreY (z) := spineAt (ChargingGeometry.entry, z)
abbrev jump (r z) := cre ((take r).j (ChargingGeometry.entry, z))

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [Choir] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
private lemma skin_jet {f : Skin} (hf : Clean false f) {z A}
    (h : ∀ p ∈ skin.dom, horizNear false (ChargingGeometry.entry, z) p → ‖f p‖ ≤ A) :
    JetBound (box ‖gg z‖⁻¹) (fun t => cre (f (ChargingGeometry.entry, t))) z A :=
  (hf.toSilk.jet_skin (skin_now z) h).cre.right fun _ hv =>
    ⟨norm_zero.trans_le (inv_nonneg_of_nonneg (tempo_pos (skin_now z).1).le), hv⟩

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
lemma core_jet (z) : JetBound (box ‖gg z‖⁻¹) coreY z (scalePowerNorm (-0.6)) :=
  skin_jet live_zero.lit.anchor.inner.y_ok (fun p hp _ =>
    (live_zero.lit.anchor.yi_le p hp).trans (by trop [MovingLoop.Room.r_upper p]))

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
lemma Live.jump_jet (hr : Live r) (z) :
    JetBound (box ‖gg z‖⁻¹) (jump r) z (readout z (-0.98)) := by
  apply skin_jet hr.lit.coda.j
  intro p hp h
  apply (hr.lit.coda.j_le p hp).trans
  rw [h.weight_eq (skin_now z), weight_now rfl]
  trop

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [Choir] [PedalLaw]
  [Engine] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
private lemma at_stride {p} (hp : p ∈ skin.dom) (f : Skin) :
    cre (TrigonometricField.dz f p) = MovingLoop.g p * cre (stride f p) := by
  rw [stride_apply, TrigonometricField.mul_apply, invG_apply hp, cOfReal_apply,
    ← Algebra.smul_def, map_smul, smul_eq_mul, ← mul_assoc,
    show point p = p from rfl, mul_inv_cancel₀ (MovingLoop.g_pos _).ne', one_mul]

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma deriv_skin (f : Skin) (z) :
    deriv (fun t => cre (f (ChargingGeometry.entry, t))) z = cre
      (TrigonometricField.dz f (ChargingGeometry.entry, z)) := by
  rw [TrigonometricField.dz, TrigonometricField.pd_apply _ _ (skin_now z)]
  exact (cre.hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_dirDerivWithin_right (f.jet (skin_now z)).reg.diff)).deriv

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [Choir.Law] in
lemma Live.potential (hr : Live r) :
    ∃ φ : 𝓡 → 𝓡, Regular φ ∧ Function.Periodic φ 1 ∧ ∀ z, deriv φ z = gg z * jump r z := by
  refine ⟨_, (take r).phi.reg.cre.comp ((RegularOn.const _).prod .id)
    (fun _ _ => skin_now _), fun z => ?_, fun z => ?_⟩
  · dsimp only
    rw [show (ChargingGeometry.entry, z + 1) =
      (ChargingGeometry.entry, z) + Frame.ez by
      exact Prod.ext (add_zero _).symm rfl, hr.lit.coda.phi.period (ChargingGeometry.entry, z)]
  rw [deriv_skin, at_stride (skin_now z), hr.lit.coda.phi_eq]

/-! ### Through identities -/

omit [Capacity] [Tune] [TuneOK] [Harp] [HarpOK] [Pedal] [Protocol] [Score] [MovingLoop]
  [Choir] [PedalLaw] [Engine] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma dirDerivWithin_audio {f : Sound} (hx : x ∈ plain.dom) :
    dirDerivWithin univ qv (fun y => cre (Packet.eval y 0 f)) x =
      cre (Packet.eval x 0 (dqS f)) := by
  have h : dqS f = Pack.map (TrigonometricField.pd qv) f :=
    Pack.ext (fun l => Packet.pd_apply _ _ _)
  rw [h, ← Packet.angle_apply 0 (Pack.map _ f), Packet.angle_map,
    TrigonometricField.pd_apply _ _ (to_mike hx)]
  exact ((((Packet.angle 0 f).jet (to_mike hx)).reg.cdat qv).clm cre).eqn

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
lemma Live.dirDerivWithin_offset (hr : Live r) (b i) (hx : x ∈ plain.dom) :
    dirDerivWithin univ qv (offset r b i) x = (eta * i.sgn) * density r b i x := by
  have h : dqS (hear r b i (Y r b i)) = (eta * i.sgn) • hear r b i (D r b i) :=
    (hr.lit.through b i).dq_y
  unfold offset glimpse
  rw [dirDerivWithin_audio hx, h, AlgHom.map_smul_of_tower, map_smul]
  rfl

omit [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec]
  [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
private lemma Live.dirDerivWithin_vacuum (hr : Live r) (hx : x ∈ plain.dom)
    (hn : x.2 ∉ (dial b i).ang) (hs : Skyline.thread b i x.2 = 0) :
    dirDerivWithin univ qv (momentum r b i) x = 0 := by
  have h : Packet.ev x (dqS (hear r b i (U r b i))) = 0 :=
    (hr.report b i).dq_vacuum hx hn hs
  unfold momentum glimpse
  rw [dirDerivWithin_audio hx, Packet.eval_at_zero, h, Pack.total_zero, map_zero]

/-! ### Seams and edges -/

variable [PlayPrice]

namespace Live

variable (hr : Live r) {F G : Face} {e : 𝓡} {p : SkinPt}
include hr

omit [Meter] [EngineSpec] [SkylineLaw] [Choir.Law] in
private lemma seam {f g : Echo} (hf : ClearEcho false F.dial f) (hg : ClearEcho false G.dial g)
    (h : Kiss F G) (hs : Seam F G f g) (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    glimpse r F.block F.strip f (F.pt p e) =
      glimpse r G.block G.strip g (G.pt p e) := by
  rw [glimpse, glimpse, Packet.eval_at_zero, Packet.eval_at_zero]
  exact congrArg (fun t => cre (Pack.total t))
    (hs.ev_sample h hf (hr.norm_phi ..) hg (hr.norm_phi ..) hp he)

omit [SkylineLaw] [Choir.Law] in
lemma kiss_offset (h : Kiss F G) (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    offset r F.block F.strip (F.pt p e) =
      offset r G.block G.strip (G.pt p e) :=
  hr.seam (hr.clear_Y ..) (hr.clear_Y ..) h (hr.lit.seam h).y hp he

omit [SkylineLaw] [Choir.Law] in
lemma kiss_momentum (h : Kiss F G) (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    momentum r F.block F.strip (F.pt p e) =
      momentum r G.block G.strip (G.pt p e) :=
  hr.seam (hr.clear_U ..) (hr.clear_U ..) h (hr.lit.seam h).note.1 hp he

omit [Meter] [EngineSpec] [SkylineLaw] [Choir.Law] in
private lemma edge {f u} (ha : F.At f u) (hf : ClearEcho false F.dial f)
    (hy : F.y ∈ yBand.dom) (hp : p ∈ skin.dom) :
    glimpse r F.block F.strip f (F.pt p 0) = cre (u p) := by
  have h : Packet.ev _ (hear r F.block F.strip f) = Pack.embed (u p) :=
    ha.ev_sample hf (hr.norm_phi ..) hy hp
  rw [glimpse, Packet.eval_at_zero, h, Pack.embed_eq, Pack.total_single]

omit [MovingLoop.Wind] [Meter] [EngineSpec] [MovingLoop.Room] [Choir.Law] in
private lemma vacuum {F : Face} (hf : F.free) (hy : F.y ∈ yBand.dom)
    (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    momentum r F.block F.strip (F.pt p e) =
      momentum r F.block F.strip (F.pt p 0) := by
  have c {t} (h : t ∈ uIcc 0 e) := (dc_norm_step h).trans he
  have m : MapsTo (F.pt p) (uIcc 0 e) plain.dom :=
    fun _ h => ⟨⟨hp, hy⟩, F.atQ_mem (c h)⟩
  let f := momentum r F.block F.strip
  have rf : RegularOn f plain.dom := reg_glimpse _ _ _ _
  have reg : Regular F.atQ := (RegularOn.const _).add ((RegularOn.const _).mul .id)
  have d t (ht : t ∈ uIcc 0 e) : dirDerivWithin univ qv f (F.pt p t) = 0 :=
    hr.dirDerivWithin_vacuum (m ht) (PlayPrice.face_off _ (c ht)) (by
      change Skyline.thread _ _ (F.atQ t) = _
      rw [F.thread_eq (c ht), ite_eq_left hf])
  apply (rf.comp ((RegularOn.const _).prod reg.onSet) m).ni.eq_of_deriv_zero
  intro t ht
  have k := (hasDerivAt_dirDerivWithin_right (rf.regAt (plain.isOpen.mem_nhds (m ht))).diff).scomp
    (h := F.atQ) t reg.atPoint.diff.hasDerivAt
  rw [d t ht, smul_zero] at k
  exact k.hasDerivWithinAt

omit [Choir.Law] in
lemma first_zero (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    momentum r Face.first.block Face.first.strip (Face.first.pt p e) = 0 := by
  rw [hr.vacuum Face.first_free zero_mem_yBand hp he]
  exact (hr.edge hr.lit.coda.first.u_at (hr.clear_U ..) zero_mem_yBand hp).trans (map_zero _)

omit [Choir.Law] in
lemma last_jump (z) (he : ‖e‖ ≤ qBand.margin) :
    momentum r Face.last.block Face.last.strip
      (Face.last.pt (ChargingGeometry.entry, z) e) = jump r z := by
  rw [hr.vacuum Face.last_free zero_mem_yBand (skin_now z) he]
  exact hr.edge hr.lit.coda.last.u_at (hr.clear_U ..) zero_mem_yBand (skin_now z)

end Live

omit [SkylineLaw] [Choir.Law] in
lemma first_center (z) :
    offset 0 Face.first.block Face.first.strip
      (Face.first.pt (ChargingGeometry.entry, z) 0) = coreY z :=
  live_zero.edge live_zero.lit.coda.first.y_at (live_zero.clear_Y ..)
    zero_mem_yBand (skin_now z)

end HarmonicTransfer.FoldingLayer.Entry.Adapter

end

end OAI.MathematicalPhysics.NavierStokes
