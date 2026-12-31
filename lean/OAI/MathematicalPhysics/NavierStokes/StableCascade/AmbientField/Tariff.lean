module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Radio
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Text
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Price actual climate against modeled stage calls

All comparisons are in sharp norms. For each writer:

* Before relaxing regularity the actual channel differs at most on
  the arrival (respectively sail) budget. This includes wall errors
  and the frozen suppression: no error arises from the raw pulse
  polynomial itself.
* Valve can be admitted on the same budget (after relaxing).
* Thus the bill transfers to the next desk by the basin order loss.

Similarly for the issued chamber environment (valve not included),
where the wide and pole inputs make exact contact with the model.

These estimates also give the temperature bills; we don't assume
writer smallness at raw runs.

-/

open OAI.Analysis.AsymptoticField.ValuationHistory

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale] [p : Params]

open Function
open Main

namespace Radio
open Aperture Basin Mesh
open PhysicalCascade (Valve)
open MemoryGeometry (Root)
open FrameRegistration.Raw (lookFeed)
open FrameRegistration.Mask (cut)
open FrameRegistration (Tm)
open PacketTravel
open Louver

/-!
## Through prefix knots and temperature

Calendar cutoffs: posed regular and singular disclosures and
wall/rough histories are available strictly before. Even if the fixed
feed scalars depend on more time, they cannot produce Main drift at
earlier knots — all Main reads start at .13.

The forecast also needs bounds through writing. We phrase these here
as one bill per ambient, on test plays.

-/

section

variable {i : ℕ}

/-- Writer temperature. Before adding the valve, even through higher orders. -/
public structure Warm (a b : ℝ) {k : Basin} (w : Cad (k.Raw i)) (u : RawBell i) : Prop where
  norm : ‖emit a b w u‖ ≤ ((Root.system i).V)⁻¹
  hot : ‖k.rawSound hotRate i w‖ ≤ (scalePower Expo.visc i)⁻¹

lemma Warm.blank {a b : ℝ} {k : Basin} {w : Cad (k.Raw i)} {u : RawBell i}
    (h : Warm a b w u) (e : u = 0) : ‖(emit a b w u).order hotRate‖ ≤ 1 := by
  have stop : (0 : RawBell i).clip a b = 0 := SmTime.ext fun _ => by simp [SmTime.clip_apply]
  rw [emit, e, stop, add_zero]
  exact h.hot.trans (inv_le_one_of_one_le₀ (one_le_scalePower (p.B_pos _).le _))

variable [SlotSession] [Width] [PoseLine] [Intake] [Downbeat] [Prelude] [Louver] [Valve] [Echoes]

public abbrev WarmFog (s : SlotSession.Session i) := Warm 0.02 0.055 (Radio.pale s) (Radio.gust s)
public abbrev WarmSky (s : SlotSession.Session i) := Warm 0.13 0.18 (plain s) (blow s)

/-- Explicit climate formulas. -/
public class Installed [c : Climate] [l : ClimateLine] : Prop where
  cabin : c = cabin
  air : l = air
  warm : Ev i, ∀ s : SlotSession.Session i, WarmFog s ∧ WarmSky s

attribute [local instance] cabin air

abbrev emitF (s : Session i) := emit 0.02 0.055 (pale s) (gust s)
abbrev emitS (s : Session i) := emit 0.13 0.18 (plain s) (blow s)

namespace Tune
variable (h : Tune i)
include h

variable {s u : Session i} {t : ℝ}

lemma through_fret
    (n : sent s t = sent u t) (g : gust s t = gust u t) :
    emitF s t = emitF u t := by
  unfold emitF
  rw [emit_apply, emit_apply, h.pale, h.pale, fret, fret, n, g]

lemma through_main (l : 0.18 ≤ Downbeat.stop i)
    (n : 0.13 ≤ t → lookFeed (gear s) t = lookFeed (gear u) t)
    (q : wallAt (Intake.wall s) t = wallAt (Intake.wall u) t)
    (g : blow s t = blow u t) :
    emitS s t = emitS u t ∧ Radio.gray s t = Radio.gray u t ∧
      Radio.bright s t = Radio.bright u t ∧ rate s t = rate u t := by
  unfold emitS rate
  rw [emit_apply, emit_apply, g, h.plain, h.plain, h.gray, h.gray,
    h.bright, h.bright, Cad.segment_apply, Cad.segment_apply]
  rcases lt_or_ge t 0.13 with a|a
  · have b : t < 0.18 := a.trans (by norm_num)
    have c := b.trans_le l
    have d : t < 1 := b.trans (by norm_num)
    simp [cut, a.not_ge, b.not_ge, c.not_ge, mem_Ico, d.not_ge]
  have r := n a
  simp only [lookFeed, wallAt, Prod.mk.injEq] at r q
  unfold song line wing upper foreign
  rw [r.1.1, r.1.2, r.2.1.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, q.1, q.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Tune

variable [Calendar] [PhysicalCascade.Almanac] [Command]

/-- Divulgence and price of the rough channels. -/
structure Rough (i : ℕ) : Prop where
  gust (s : Session i) : ‖gust s‖ ≤ (PhysicalCascade.high 956 i)⁻¹
  blow (s : Session i) : ‖blow s‖ ≤ (PhysicalCascade.high 955 i)⁻¹
  zero (s : Session i) : Blank s → Radio.gust s = 0 ∧ Radio.blow s = 0
  past {s u : Session i} {a j} : Past s u a j →
    ∀ t < Calendar.time i a j,
      Radio.gust s t = Radio.gust u t ∧ Radio.blow s t = Radio.blow u t

omit [Width] [Intake] [Downbeat] [Prelude] [Louver] [Echoes] in
lemma rough [Valve.Paid] [HarmonicTransfer.FarApart] : Ev i, Rough i := by
  filter_upwards [fits, Valve.Paid.good] with i f v
  have l (s : Session i) : ‖gust s‖ ≤ ‖Valve.minus s‖ :=
    (PktStream.wrap_spec f.pos f.cost _).1
  have r (s : Session i) : ‖blow s‖ ≤ ‖Valve.main s‖ :=
    (PktStream.wrap_spec f.pos f.cost _).1
  refine ⟨fun s => (l s).trans (v.minus_le s), fun s => (r s).trans (v.main_le s), ?_, ?_⟩
  · intro s h
    obtain ⟨a, b, _⟩ := v.blank s h
    exact ⟨by simpa [a] using l s, by simpa [b] using r s⟩
  · intro s u a j p t ht
    obtain ⟨b, c⟩ := v.past p t ht
    exact ⟨PktStream.wrap_congr f.pos f.cost _ b, PktStream.wrap_congr f.pos f.cost _ c⟩

lemma forecast [HarmonicTransfer.FarApart] [Minus] [Prelude.Notes] [Downbeat.Ready] [Oiled]
    [Helm.Pinpoint] [FrameRegistration.Score] [PoseLine.Charged] [Valve.Paid] [Intake.Charged]
    (paid : Ev i, ∀ s : Session i, WarmFog s ∧ WarmSky s) : Climate.Forecast := by
  refine ⟨fun _ => rfl, ?_⟩
  filter_upwards [tune, rough, PoseLine.Charged.good, Downbeat.Ready.times, paid]
    with i h v d n q
  refine ⟨fun s => (q s).1.norm, fun s => (q s).2.norm, v.blow, ?_, ?_, ?_⟩
  · intro s p
    obtain ⟨a, b⟩ := v.zero s p
    exact ⟨(q s).1.blank a, (q s).2.blank b, b⟩
  · intro s u a j p t ht
    obtain ⟨b, c⟩ := v.past p t ht
    have k := d.past p
    obtain ⟨l, m, f, g⟩ := h.through_main n.1
      (fun e => k.feed (le_trans (by norm_num) (e.trans ht.le)) ht)
      ((Intake.Charged.wall i).earlier p t ht) c
    exact ⟨h.through_fret (k.minus ht) b, l, Prod.ext m f, g, c⟩
  · intro s u a j p ht
    have eq := (d.past p).feed (le_trans (by norm_num) ht)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < _) ht)
    have r := congrArg (·.2.1.2) eq
    exact ⟨r, congrArg Prod.snd r⟩

end

open RegularStages Budget
open HarmonicTransfer (FarApart)

/-! ## Pointwise comparison -/

variable {r : ℝ}

lemma cut_bill {k : Basin} {a b : Tm} {A B : RepresentativeSequence ℝ}
    {w : ∀ i, Cad (k.Raw i)} {f : ∀ i, ℝ → k.Raw i} {z : k.Wind} {g : Tm → k.Vel}
    (hr : 0 ≤ r)
    (hz : ∀ t, z t = cut a b t (g t))
    (ha : Hyper.mk A = a) (hb : Hyper.mk B = b)
    (hw : Ev i, ∀ t, w i t = cut (A i) (B i) t (f i t))
    (h : ∀ T, Hyper.mk T ∈ Ico a b →
      Approximates (VS.of k.Vel) r (fun i => f i (T i)) (g (Hyper.mk T))) :
    Approximates (VS.of k.Wind) r w z := by
  subst a b
  refine Approximates.cad_iff.mpr fun T => ?_
  rw [hz, cut]
  split <;> rename_i l
  · refine (h T l).congr ?_
    transfer i [l, hw]
    rw [hw, cut, ite_eq_left l]
  · apply Approximates.of_represents _ hr
    refine Represents.zero.congr ?_
    transfer i [l, hw]
    rw [hw, cut, ite_eq_right l]

/-- A desk balance (before vent passages). -/
structure Balance (r : ℝ) : Prop where
  lo : (fee 954)⁻¹ ≤ r
  hi : r ≤ (fee 951.6)⁻¹

omit [Scale] in
lemma Balance.nonneg (h : Balance r) : 0 ≤ r :=
  (inv_pos.mpr (Real.exp_pos _)).le.trans h.lo

omit [Scale] in
lemma Balance.room [FarApart] (h : Balance r) :
    r ≤ r * fee 930 :=
  le_mul_of_one_le_right h.nonneg (by tfast)

lemma adjust [Vent] [Vent.Law] [Louver] [Tracks] [FarApart]
    (hr : Balance r) (a k) {J j Q q q'}
    (h : Represents J j) (pays : Represents Q q) (e : ‖q' - q‖ ≤ Repinning.bias) :
    Approximates (VS.of k.Vel) r
      (fun i => (spout i).reg a k (J i - Q i)) (Vent.reg a k (j - q')) := by
  refine ⟨_, (Tracks.reg a k).rep (h.sub pays), ?_⟩
  rw [← map_sub, sub_sub_sub_cancel_left]
  refine ((Vent.reg a k).le_opNorm _).trans ?_
  exact (mul_le_mul (Vent.Law.reg_norm _ _) e (norm_nonneg _) (by tfast)).trans
    (le_trans (by tfast) hr.lo)

lemma weight {A} {a : 𝓡} {k : Basin} {X} {x : k.Vel}
    (pays : Represents A a) (e : ‖a‖ ≤ 1) (h : Approximates (VS.of k.Vel) r X x) :
    Approximates (VS.of k.Vel) r (fun i => A i • X i) (a • x) := by
  obtain ⟨z, q, d⟩ := h
  refine ⟨_, pays.smul q, ?_⟩
  rw [← smul_sub]; exact um_smul_left e d

/-! ## The two payments for writing -/

lemma writer [FarApart]
    (hr : Balance r) {a b : Tm} {A B : ℝ}
    {k : Basin} {w : ∀ i, Cad (k.Raw i)} {f : ∀ i, ℝ → k.Raw i}
    {z : CapsuleExposure.Bell.X} {g : Tm → k.Vel}
    {u : ∀ i, RawBell i} {cash : ℚ}
    (hz : Sound k (fun t => cut a b t (g t)) z)
    (n : ∀ t ∈ Ico a b, ‖g t‖ ≤ calm)
    (hu : Ev i, ‖u i‖ ≤ (PhysicalCascade.high cash i)⁻¹)
    (hc : (fee cash)⁻¹ ≤ r)
    (ha : Hyper.std A = a) (hb : Hyper.std B = b)
    {q : ∀ i, Cad (k.Raw i)} (hq : Represents q (0 : k.Wind))
    (hw : Ev i, ∀ t, w i t = cut A B t (f i t + q i t))
    (h : ∀ T, Hyper.mk T ∈ Ico a b →
      Approximates (VS.of k.Vel) r (fun i => f i (T i)) (g (Hyper.mk T))) :
    Approximates CapsuleExposure.Bell (r * fee 930) (fun i => emit A B (w i) (u i)) z ∧
      (Ev i, Warm A B (w i) (u i)) := by
  obtain ⟨v, hv, rfl⟩ := hz.wind
  obtain ⟨x, pays, d⟩ := cut_bill hr.nonneg hv ha hb hw (fun T ht => by
    have e := Rep.atMk hq T
    rw [MCad.zero_apply] at e
    simpa only [add_zero] using (h T ht).add (Approximates.of_represents e hr.nonneg))
  have rough : Approximates CapsuleExposure.Bell r (fun i => (u i).clip A B) 0 := by
    apply Approximates.mono _ hc
    rw [fee, ← Real.exp_neg]
    apply (Approximates.iff_growth (x' := 0) (A := CapsuleExposure.Bell) Represents.zero).mpr
    rw [sub_zero]
    apply Growth.of_le_scalePower
    rw [scalePower_neg]
    exact hu.mono fun _ hi => (SmTime.norm_clip ..).trans hi
  have gain (m) {y s} (hy : ‖y‖ ≤ s) : ‖k.sound m y‖ ≤ k.pot m * s :=
    ((k.sound _).le_opNorm _).trans
      (mul_le_mul (k.norm_sound _) hy (norm_nonneg _) (Real.exp_pos _).le)
  have smooth : Approximates CapsuleExposure.Bell (r * fee 930)
      (fun i => k.rawSound sampleRate i (w i)) (k.sound sampleRate v) := by
    refine ⟨_, k.represents_sound sampleRate pays, ?_⟩
    rw [← map_sub, mul_comm r]
    refine (gain _ d).trans (mul_le_mul_of_nonneg_right ?_ hr.nonneg)
    cases k <;> tfast
  have bill := smooth.add (rough.mono hr.room)
  rw [add_zero] at bill
  refine ⟨bill, ?_⟩
  have nv : ‖v‖ ≤ calm := by
    refine MCad.norm_le fun t => ?_
    rw [hv, cut]
    split
    · exact n t ‹_›
    rw [norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨z, zp, dz⟩ := bill
  have chip : r * fee 930 ≤ calm :=
    (mul_le_mul_of_nonneg_right hr.hi (Real.exp_pos _).le).trans (by tfast)
  have nx := um_transfer nv d (hr.room.trans chip)
  have hot : ‖k.sound hotRate x‖ < Real.exp (-Expo.visc) :=
    (gain _ nx).trans_lt (by cases k <;> tfast)
  have warm : ‖z‖ < Real.exp (-Expo.visc) :=
    um_pass_lt ((dz.trans chip).trans_lt (by tfast))
      ((gain _ nv).trans_lt (by cases k <;> tfast))
  filter_upwards [zp.eventually_lt warm, (k.represents_sound _ pays).eventually_lt hot]
    with i hnorm hhot
  rw [scalePower_neg] at hnorm hhot
  exact ⟨hnorm.le, hhot.le⟩

/-! ## Minus -/

open Rig ReturnCalibration

wvariable Vent.Law Tracks
variable [FarApart] [HarmColShift] [SlotSession] [PoseLine]

section
wvariable Suppressed Prelude.Notes
variable {s : Test} {x : Black.X}

lemma fret_approx (hr : Balance r)
    (n : Represents (fun i => sent (s i)) x.1) {T} (ht : Hyper.mk T ∈ fogSlot) :
    Approximates (VS.of fog.Vel) r (fun i => fret (s i) (T i)) (Read.black x (Hyper.mk T)) :=
  adjust hr _ _ (resize_represents (Rep.atMk n T))
    (Pre.q_represents (Hyper.projectsTo_mk.mp (during (fog_life ht))))
    (Suppressed.fog ht)

wvariable Valve.Paid Downbeat.Ready Echoes.Clear Oiled Report
variable [Width] [Intake] [Funded]

attribute [local instance] air

lemma minus_fare (n : Represents (fun i => sent (s i)) x.1)
    (v : Represents (fun i => (Root.system i).τ) x.2)
    (ok : StageMaps.minus.Ok x) :
    Approximates CapsuleExposure.Fog (pay .minus s)
      (fun i => ClimateLine.fog (s i)) (StageMaps.minus.out x) ∧
      (Ev i, WarmFog (s i)) := by
  have hr : Balance (pay .arrive s) := ⟨Funded.lower .., Funded.upper ..⟩
  have hw := tune.mono fun i h => h.pale (s i)
  obtain ⟨bill, temp⟩ := writer hr (Report.fog_out x) ((Report.minus_ok x).mp ok).2
    (rough.mono fun i g => g.gust (s i)) (le_trans (by tfast) hr.lo)
    (Hyper.std_ofScientific ..) (Hyper.std_ofScientific ..)
    Echoes.Clear.minus.zero hw (fun _ => fret_approx hr n)
  rw [← Report.visible] at v
  exact ⟨(bill.prod (Approximates.of_represents v (hr.nonneg.trans hr.room))).mono (Funded.minus s),
    temp⟩

end

/-! ## Main -/

variable {s : Test} {x : Blue.X}
  (hr : Balance r) (n : Represents (fun i => gear (s i)) x.1)
include hr n
wvariable Mist.Prices Defaults Downbeat.Ready

open Read Vent

lemma wing_approx (k : Basin) {T} (ht : Hyper.mk T ∈ stage) :
    Approximates (VS.of k.Vel) r (fun i => wing (s i) k (T i))
      (reg .narrow k (x.1.1.1 (Hyper.mk T) - narrowBase (Hyper.mk T))) := by
  have p := during (stage_life ht)
  refine adjust hr _ _ (Rep.atMk n.fst.fst T) (Down.q_represents (Hyper.projectsTo_mk.mp p)) ?_
  rw [Defaults.narrow ht, Mist.base, Pi.add_apply, add_sub_cancel_left]
  exact Mist.Prices.mist.loan.bound (span_hours (stage_col ht))

lemma line_approx {T} (ht : Hyper.mk T ∈ stage) :
    Approximates (VS.of high.Vel) r (fun i => line (s i) (T i))
      (Read.line (Hyper.mk T) (FrameRegistration.lookFeed x.1 (Hyper.mk T))) := by
  have w := (Tracks.reg .wide high).rep (Rep.atMk n.fst.snd T)
  rw [Read.line]
  split <;> rename_i b
  · have p := cross_represents (Hyper.projectsTo_mk.mp (during (stage_life ht)))
    refine ((weight p (MixLaw.norm _) (wing_approx hr n high ht)).add
      (Approximates.of_represents ((Represents.one.sub p).smul w) hr.nonneg)).congr ?_
    transfer i [b]
    rw [line, ite_eq_left b]
    rfl
  · have f := n.snd.snd
    have j := Tracks.pole (f.snd.snd.prod (Rep.atMk f.fst T)) (Rep.atMk f.snd.fst T)
    refine (Approximates.of_represents (A := VS.of high.Vel)
      ((Represents.one.add (Rep.atMk n.snd.fst.fst T)).smul (w.add j)) hr.nonneg).congr ?_
    transfer i [b]
    rw [line, ite_eq_right b]
    rfl

variable [Width] [Intake]
  (w : Approximates Wall r (fun i => Intake.wall (s i)) x.2)
include w

lemma song_approx {T} (ht : Hyper.mk T ∈ stage) :
    Approximates (VS.of low.Vel) r (fun i => song (s i) (T i)) (blue x (Hyper.mk T)) :=
  (wing_approx hr n low ht).add (w.fst.atCad rfl)

wvariable Dock Prelude.Notes Report Echoes Oiled
variable [Valve]

attribute [local instance] air

lemma env_approx :
    Approximates WEnv r (fun i => ClimateLine.env (s i)) (StageMaps.main.out x).2 := by
  have p := Report.post x
  have l : Approximates Low r (fun i => gray (s i)) (StageMaps.main.out x).2.1.1 := by
    refine cut_bill (k := low) hr.nonneg p.low (Hyper.std_ofScientific ..) Dock.stop.symm
      (tune.mono fun i h => h.gray (s i)) ?_
    intro T ht
    have b : Hyper.mk T ∈ stage :=
      handoff_span ⟨le_trans (by norm_num) ht.1, ht.2.trans_eq Dock.stop⟩
    rw [Defaults.seed]
    exact (Approximates.of_represents (Rep.atMk Down.wind_represents T) hr.nonneg).add
      (song_approx hr n w b)
  have h : Approximates High r (fun i => bright (s i)) (StageMaps.main.out x).2.1.2 := by
    refine cut_bill (k := high) hr.nonneg p.high Dock.stop.symm Age.last_eq.symm
      (tune.mono fun i h => h.bright (s i)) ?_
    intro T ht
    rw [Dock.stop] at ht
    have b : Hyper.mk T ∈ stage :=
      ⟨le_trans (by norm_num) (handoff_slot.1.trans ht.1), ht.2⟩
    exact (line_approx hr n b).add (w.snd.atCad rfl)
  have c : Represents (fun i => ((gear (s i)).2.1.2.2, rate (s i))) (StageMaps.main.out x).2.2 := by
    have e : (StageMaps.main.out x).2.2 =
        (x.1.2.1.2.2, MCad.segment (X := 𝓡) 1 Age.last x.1.2.1.1) := by
      refine Prod.ext p.viscosity (MCad.ext (X := 𝓡) fun t => ?_)
      dsimp only
      rw [p.rate, MCad.segment_apply]
      rfl
    rw [e, Age.last_eq]
    exact n.snd.fst.snd.snd.prod (Rep.segment n.snd.fst.fst rfl rfl)
  exact (l.prod h).prod (Approximates.of_represents c hr.nonneg)

omit hr w
wvariable Valve.Paid Funded Echoes.Clear

lemma main_fare (w : Approximates Wall (pay .sail s) (fun i => Intake.wall (s i)) x.2)
    (ok : StageMaps.main.Ok x) :
    Approximates CapsuleExposure.Sky (pay .main s)
      (fun i => ClimateLine.sky (s i)) (StageMaps.main.out x).1 ∧
    Approximates WEnv (pay .main s)
      (fun i => ClimateLine.env (s i)) (StageMaps.main.out x).2 ∧
      (Ev i, WarmSky (s i)) := by
  have hr : Balance (pay .sail s) := ⟨Funded.lower .., Funded.upper ..⟩
  have p := Report.post x
  have hw := tune.mono fun i h => h.plain (s i)
  obtain ⟨bill, temp⟩ := writer hr p.sky ((Report.main_ok x).mp ok).2.2
    (rough.mono fun i g => g.blow (s i)) (le_trans (by tfast) hr.lo)
    (Hyper.std_ofScientific ..) (Hyper.std_ofScientific ..)
    Echoes.Clear.main.zero hw (fun _ ht => song_approx hr n w
      (handoff_span ⟨ht.1, ht.2.trans_le handoff_slot.1⟩))
  have v := n.snd.fst.snd
  rw [← p.viscosities] at v
  exact ⟨(bill.prod (Approximates.of_represents v (hr.nonneg.trans hr.room))).mono (Funded.main s),
    (env_approx hr n w).mono (hr.room.trans (Funded.main s)), temp⟩

end Radio

end

/-!
## Billing climate in mesh tests

Link the local stage calculations to the firmware response.

-/

open Radio Mesh

attribute [local instance] cabin air

public theorem issueClimate [HarmColShift] :
    WStep (HarmonicTransfer.FarApart Mist.Prices Rig.Defaults Rig.Suppressed Report Dock Echoes.Clear
        PhysicalCascade.Valve.Paid PoseLine.Charged Intake.Charged Intake.Fare PoseLine.Fare
        Funded ControllerOperation.Rider Vouched Louver.Oiled Louver.Tracks Vent.Law
        PacketTravel.Prelude.Notes Main.Downbeat.Ready)
      (Climate ClimateLine Climate.Forecast Climate.Licensed Installed : ClimateLine.Fare) := by
  filter_upwards with p
  intros
  have pay (s : Test) :
      Approximates CapsuleExposure.Fog (SlotSession.pay .minus s)
        (fun i => ClimateLine.fog (s i)) (model s).film.fog.val ∧
      Approximates CapsuleExposure.Sky (SlotSession.pay .main s)
        (fun i => ClimateLine.sky (s i)) (model s).film.sky.val ∧
      Approximates WEnv (SlotSession.pay .main s)
        (fun i => ClimateLine.env (s i)) (model s).film.air.r.val ∧
      (Ev i, WarmFog (s i) ∧ WarmSky (s i)) := by
    have h := ControllerOperation.Rider.response (Vouched.small s)
    have v : Represents (fun i => (MemoryGeometry.Root.system i).τ) (model s).film.vis.val := by
      rw [h.vis]
      have k := represents_cpowN (-(Budget.vp 936))
      rw [scalePower_neg] at k
      exact k
    have n := PoseLine.Fare.bundle s
    obtain ⟨o, e⟩ := h.valid.fog
    obtain ⟨b, d⟩ := h.valid.air
    obtain ⟨p, f⟩ := minus_fare (s := s) (x := ((model s).film.feedMinus.val,
      (model s).film.vis.val)) n.snd.fst.fst v o
    obtain ⟨q, r, g⟩ := main_fare (x := ((model s).film.feed.val, (model s).film.envWall.val))
      n.fst.fst.snd (Intake.Fare.wall s) b
    unfold RegularStages.Film.sky
    rw [← e, ← d]
    exact ⟨p, q, r, f.and g⟩
  have warm : Ev i, ∀ s : SlotSession.Session i, WarmFog s ∧ WarmSky s :=
    holds_all_dep.mpr (fun s => (pay s).2.2.2)
  exact ⟨cabin, air, forecast warm, licensed, ⟨rfl, rfl, warm⟩,
    ⟨fun s => (pay s).1, fun s => (pay s).2.1, fun s => (pay s).2.2.1⟩⟩

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
