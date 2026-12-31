module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Theme
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Actual climate

In contrast to the modeled maps, this assembly

* uses no static narrow ledger correction;
* adds echo payment for the residual;
* includes a second, rough channel from the external hardware.

We pay for echo corrections here, construct both climates,
and certify agreement in chamber apertures. See `Tariff` for
chronology and billing.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Function
open Main

/-!
## Pulse correction in writing and preparation

The correction from literal score to pulse is a periodized `Spool`
of rapid cost. We record it through the closed interval at issue
(it vanishes at the two endpoints). In writing we run with this in
the residual, which has no effect on its descent.
-/

section

open Downbeat
open Cage Basin
open LayerGeneration

namespace Rect
open LocalizedVorticity Metric

structure Fit (s : ControlBudget) (L C : ℝ) : Prop where
  len : s.L = L
  fee : s.P = C
  supp : s.S ⊆ closedBall 0 (L / 4)

omit [Scale] p in
lemma rectify {s L C} (h : Fit s L C) (hl : 0 < L) (hc : 0 < C)
    {a b w H} (hw : Realizes s a b w H) :
    ∃ d, Spool L C⁻¹ d s.ε ∧ EqOn d 0 (Ioo a b)ᶜ ∧
      ∀ t ∈ Icc a b, periodize L (w.V t) - H t = periodize L (d t) := by
  obtain ⟨u, v, hp, hv, hu⟩ := hw
  have hd : s.Field a b s.ε (v - u) := by
    have f := hp.field
    apply hp.wave_field.sub_of f.rest f.supp f.div f.smooth
    rw [← neg_sub u v]
    exact fun k z => (hp.error.jet k z).neg
  have spool {d M} (f : s.Field a b M d) : Spool L C⁻¹ d M :=
    ⟨inv_pos.mpr hc, hl, fun t x hx => h.supp (by_contra fun hn => hx (f.supp t x hn)), f.div,
      h.fee ▸ show G2 s.P⁻¹ _ _ from fun k z _ => f.jet k z⟩
  refine ⟨_, spool hd, fun t => hd.rest t, fun t ht => ?_⟩
  rw [hv ht, hu ht, h.len, Pi.sub_apply, periodize_sub hl
    ((spool hp.wave_field).compact _) ((spool hp.field).compact _)]

open MemoryGeometry

lemma fit_rental [Rental] [Rental.Sound] (s : ResponseSwitch.Phase) :
    Ev i, Fit (Rental.caps s i).pay (P i) ((Root.system i).payP s) := by
  filter_upwards [Rental.Sound.funds] with i h
  exact ⟨rfl, rfl, (h s).supports.trans (closedBall_subset_closedBall
    (div_le_div_of_nonneg_left (scalePower_pos ..).le (by norm_num) (by norm_num)))⟩

lemma fit_venue [LayerGeneration.Cache] [Cache.Pins] [Venue] [Venue.Ap] :
    Ev i, Fit (Venue.pay i) (P i) (PhysicalCascade.cash 213.5 i) := by
  filter_upwards [Venue.Ap.aperture, Venue.Ap.length, Cache.Pins.has] with i h l c
  refine ⟨l, h.cost.trans c.at_100000, closedBall_subset_closedBall ?_⟩
  change (Venue.booth i).W ≤ scalePower (p.S 218) i / 4
  rw [← l]
  linarith [h.length, h.supp]

end Rect

/-! ### Preparation layer -/

omit [Scale] p in
theorem issueMatinee :
    WStep (Sunroof Prepares Venue.Ap Cache.Pins) (: Matinee) := by
  filter_upwards with p
  intros
  have h : Ev i, ∃ d, Spool (P i) (PhysicalCascade.cash 213.5 i)⁻¹ d (Venue.pay i).ε ∧
      EqOn (Cloud.sky i - (Premiere.program i).H)
        (fun t => periodize (P i) (d t)) (Icc 0.18 (stop i)) := by
    filter_upwards [Prepares.prepares, Sunroof.handoff, Rect.fit_venue] with i hp hc hf
    obtain ⟨d, g, _, e⟩ := Rect.rectify hf (scalePower_pos ..) (scalePower_pos ..) hp
    exact ⟨d, g, fun t ht => by rw [Pi.sub_apply, hc t ht.2, e t ht]⟩
  constructor
  · have tiny := rapid_iff_le_scalePower.mp Venue.Ap.rapid (-(Expo.visc * p.B 955))
    rw [scalePower_neg] at tiny
    filter_upwards [h, tiny] with i ⟨d, g, e⟩ c t ht k
    rw [← Pi.sub_apply, e ht]
    exact (g.per_jet.slice g.width.le t k).weaken ((le_abs_self _).trans c)
  · filter_upwards [h] with i ⟨d, g, e⟩
    have cx : CxPer ∞ (P i) (fun t => periodize (P i) (d t)) (Icc 0.18 (stop i)) :=
      ⟨cxOn_of_contDiff g.per_jet.smooth, fun _ _ => isPer_periodize _ _⟩
    exact ⟨(cx.cxRPer g.period isCompact_Icc).congr e, fun t ht =>
      (congrArg coordDivergence (e ht)).trans (g.per_sol t)⟩

/-! ### Writing phases -/

structure Correction (k : Basin) (a b : ℝ) (H G : Reels) (e : ∀ i, Cad (k.Raw i)) : Prop where
  zero : Represents e (0 : k.Wind)
  works : Ev i, ∀ t ∈ Icc a b, H i t + (e i t : R3 → R3) = G i t

open MemoryGeometry

private lemma via_rental [Rental] [Rental.Sound] (k : Basin) (s : ResponseSwitch.Phase)
    (h : Ev i, k.radius i ≤ ((Root.system i).payP s)⁻¹ / 16)
    {a b} {w : RepresentativeSequence SeedWave} {H : Reels}
    (hw : Ev i, Realizes (Rental.caps s i).pay a b (w i) (H i)) :
    ∃ e, Correction k a b H (fun i t => periodize (P i) ((w i).V t)) e := by
  have hex : Ev i, ∃ e : Cad (k.Raw i), ‖e‖ ≤ (Rental.caps s i).pay.ε ∧
      ∀ t ∈ Icc a b, H i t + (e t : R3 → R3) = periodize (P i) ((w i).V t) := by
    filter_upwards [Rect.fit_rental s, h, hw] with i hf hr hw
    obtain ⟨d, g, q, n⟩ := Rect.rectify hf (scalePower_pos ..)
      (by cases s <;> exact scalePower_pos ..) hw
    obtain ⟨e, j⟩ := g.play q (scalePower_pos ..) hr
    exact ⟨e, j.norm, fun t ht => by rw [j.note, ← n _ ht, add_sub_cancel]⟩
  obtain ⟨e, he⟩ := holds_exists_dep.mp hex
  have he' : Rapid e := (Rental.Sound.rapid s).mono (he.mono fun _ hi => hi.1.trans (le_abs_self _))
  exact ⟨e, represents_zero_iff.mpr he', he.mono fun _ hi => hi.2⟩

open PacketTravel

class Echoes where
  minus : ∀ i, Cad (fog.Raw i)
  main : ∀ i, Cad (low.Raw i)

class Echoes.Clear [Echoes] [Prelude] [Downbeat] [Overture] : Prop where
  minus : Correction fog 0.02 0.055 (fun i => (Overture.minus i).H) Pre.per Echoes.minus
  main : Correction low 0.13 0.18 (fun i => (Overture.main i).H) Down.per Echoes.main

omit [Scale] p in
theorem issueEchoes :
    WStep (HarmonicTransfer.FarApart Prelude.Record Writes Rental.Sound) (Echoes : Echoes.Clear) := by
  filter_upwards with p
  intros
  have h : Ev i, Realizes (Rental.caps .late i).pay 0.02 0.055 (Prelude.w i)
      (Overture.minus i).H := by
    rw [show (0.02 : ℝ) = 0.020 by norm_num]
    exact Prelude.Record.linked
  obtain ⟨e, g⟩ := via_rental fog .late
    (show Ev i, fog.radius i ≤ (PhysicalCascade.cash 145.5 i)⁻¹ / 16 by growth) h
  obtain ⟨f, j⟩ := via_rental low .early
    (show Ev i, low.radius i ≤ (PhysicalCascade.cash 213.5 i)⁻¹ / 16 by growth) Writes.writes
  rw [show (0.130 : ℝ) = 0.13 by norm_num] at j
  let z : Echoes := ⟨e, f⟩
  exact ⟨z, g, j⟩

/-! ### Sharp extension -/

omit p in
private lemma gentle {q r : ℝ} {G : Reels}
    (hj : Ev i, G2 (scalePower q i)⁻¹ (uncurry (G i)) (scalePower q i))
    (hc : q ≤ r) : ∃ w, Gentle w (Real.exp r) ∧ FieldRep G w := by
  obtain ⟨_, h, j⟩ := FieldRep.exists_cheap hj
  have le := Real.exp_le_exp.mpr hc
  exact ⟨_, ⟨h.reg, fun z => ((j z).mono_set fun _ hx =>
    le_trans hx (inv_anti₀ (Real.exp_pos _) le)).mono le⟩, h⟩

omit p in
lemma FieldRep.records {G H : Reels} {w I} (h : FieldRep G w)
    (he : Ev i, EqOn (H i) (G i) (I i)) : Records w I H := by
  intro _ _ _ _ ht hi hx
  refine (h.plays ht hx).congr ?_
  filter_upwards [he, hi] with i e ti
  exact congrFun (e ti).symm _

lemma Correction.records {k a b H G e} (h : Correction k a b H G e)
    {w} (hw : Records w (fun _ => Icc a b) G) : Records w (fun _ => Icc a b) H := by
  intro T t X x ht hi hx
  have hz : VRep (fun i => e i (T i) (X i)) 0 := by
    simpa using k.represents_hear (Rep.atCad h.zero (rfl : Hyper.mk T = _)) hx
  rw [← sub_zero (w t x)]
  refine ((hw ht hi hx).sub hz).congr ?_
  filter_upwards [h.works, hi] with i h ti
  rw [← h _ ti, Pi.add_apply, add_sub_cancel_right]

omit [Scale] p in
theorem issueFront :
    WStep (HarmonicTransfer.FarApart Ready Louver.Oiled
      Prelude.Notes Theme.Schedule Theme.Prologue Sunroof
        Echoes.Clear)
      (: Front) := by
  filter_upwards with p
  intros
  constructor
  · obtain ⟨w, g, h⟩ := gentle (G := Pre.per) (r := p.S 145.1)
      (Pre.band.mono fun _ hi => hi.spool.per_jet) (by separate)
    exact ⟨w, g, Echoes.Clear.minus.records (fun _ _ _ _ ht _ hx => h.plays ht hx)⟩
  · obtain ⟨w, g, h⟩ := gentle Theme.mild (r := p.S 209.7) (by separate)
    refine ⟨w, g, Echoes.Clear.main.records (h.records ?_), h.records ?_⟩
    · filter_upwards [Theme.handoff, Ready.times] with i f j t ht
      exact (f _ (ht.2.trans j.1)).symm
    · filter_upwards [Theme.Prologue.plays] with i hi t ht
      exact (hi _ ht).eq_of_nhds
  · have hz (k) := low.represents_sound k Echoes.Clear.main.zero
    simp only [map_zero] at hz
    refine ⟨_, hz _, fun k => ((hz k).zero_iff.mp rfl).mag, ?_⟩
    filter_upwards [Echoes.Clear.main.works, Sunroof.handoff, Ready.times] with i e h j t ht
    exact (e t ⟨ht.1, ht.2.le⟩).trans (h _ (ht.2.le.trans j.1)).symm

end

/-!
## Radio

Equation guide:

* `fret` = minus residual (before echo).
* `song` = Main residual (before echo), including wall.
* `line` = Main high, before wall.
* `pale`, `plain` = through writing plus echo.
* `gray`, `bright` = after writing.
* `gust`, `blow` = the rough channels (minus, Main).
* `emit` = writing, plus rough.

-/

namespace Radio
open Aperture Basin Mesh
open PhysicalCascade (Valve)
open MemoryGeometry (Root)
open FrameRegistration.Raw (feed)
open FrameRegistration.Mask (cut)
open FrameRegistration (HighJet)
open PacketTravel
open Louver

/-! ## Crossfade -/

abbrev stride (i) := 0.1 * (scalePower (p.S 210) i)⁻¹

def cross (i t) := 1 - cramp.raw (0.30 + stride i) (stride i) t

private lemma stride_pos (i) : 0 < stride i :=
  mul_pos (by norm_num) (inv_pos.mpr (scalePower_pos ..))

lemma transition (i) : 0.30 < Raw.wideBegin i :=
  lt_add_of_pos_right _ (mul_pos (by norm_num) (inv_pos.mpr (scalePower_pos ..)))

lemma cross_left (i) {t} (ht : t ≤ 0.30) : cross i t = 1 :=
  sub_eq_self.mpr (cramp.raw_left (stride_pos i) (ht.trans (le_add_of_nonneg_right
    (stride_pos i).le)))

lemma cross_right {i t} (ht : Raw.wideBegin i ≤ t) : cross i t = 0 := by
  refine sub_eq_zero.mpr (cramp.raw_right (stride_pos i) ?_).symm
  convert ht using 1; unfold Raw.wideBegin stride; ring

private lemma cad_cross (i) : IsCad (cross i) :=
  .ofContinuous
    (continuous_const.sub (cramp.raw_smooth _ _).continuous)
    ⟨0, tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun _ ht =>
      (cross_right ht).symm)⟩
    ⟨1, tendsto_const_nhds.congr' ((eventually_le_atBot _).mono fun _ ht =>
      (cross_left i ht).symm)⟩

lemma cross_represents {T t} (h : Represents T t) : Represents (fun i => cross i (T i)) (mix t) := by
  have w : Represents stride ((0.1 : 𝓡) * gap) :=
    Represents.mul (Represents.ofScientific ..) ((represents_cpowN _).inv (cpowN_pos _).ne')
  exact Represents.one.sub ((cramp.sm ((Represents.ofScientific ..).add w) w
    (mul_pos (by norm_num) (inv_pos.mpr (cpowN_pos _))).ne').repOn trivial h)

/-! ## Playing -/

omit [Scale] p in
private lemma cad_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℝ → ℝ} {x : ℝ → X} (h : IsCad a) (g : IsCad x) :
    IsCad (fun t => a t • x t) :=
  (h.prod g).map (continuous_fst.smul continuous_snd)

def frame {X : Type} [NormedAddCommGroup X] (a b : ℝ) (f : ℝ → X) : Cad X :=
  Classical.epsilon fun w => ∀ t, w t = cut a b t (f t)

omit [Scale] p in
private lemma framed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} {f : ℝ → X} (h : IsCad f) :
    ∀ t, frame a b f t = cut a b t (f t) :=
  Classical.epsilon_spec (p := fun w : Cad X => ∀ t, w t = cut a b t (f t))
    ⟨Cad.segment a b (Cad.mk f h), fun _ => Cad.segment_apply ..⟩

variable {i : ℕ}

abbrev sampleRate := 1000000
abbrev hotRate := 1000011

/-- Writer output. -/
def emit (a b : ℝ) {k : Basin} (w : Cad (k.Raw i)) (u : RawBell i) : RawBell i :=
  k.rawSound sampleRate i w + u.clip a b

lemma emit_apply (a b : ℝ) {k : Basin} (w : Cad (k.Raw i)) (u : RawBell i) (t) :
    emit a b w u t = k.rawThin sampleRate i (w t) + cut a b t (u t) := by
  rw [emit, SmTime.add_apply, SmTime.clip_apply]; rfl

open Raw (Field aperture)
open PoseLine (bundle)

private lemma write {l r t} (ht : t ∈ Ico l r) {k : Basin}
    {w : Cad (k.Raw i)} {v e : k.Raw i} (h : w t = cut l r t (v + e)) {g f : Field}
    (q : g + (e : Field) = f) (z : RawBell i) (y) :
    g y + emit l r w z t y = f y + v y + z t y := by
  rw [mem_Ico] at ht
  rw [emit_apply, h, cut, cut, ite_eq_left ht, ite_eq_left ht, ← q, SolX.add_apply,
    ← add_assoc, Pi.add_apply]
  change g y + (v + e) y + _ = _
  rw [add_comm v, SolX.add_apply, ← add_assoc (g y)]

abbrev resize (i : ℕ) : HighJet →L[ℝ] HighJet :=
  VJet.scale (aperture i .minus / aperture i .wide)

lemma resize_represents [HarmColShift] {K k} (h : Represents K k) :
    Represents (fun i => resize i (K i)) (resizeMinus k) :=
  VJet.represents_cscale (minus.radius_represents.div wide.radius_represents wide.positive.ne') h

/-- Support budget for admitting both rough channels. -/
structure Fits (i : ℕ) : Prop where
  pos : 0 < P i
  cost : PhysicalCascade.cash 218.1 i < P i / 2

lemma fits [HarmonicTransfer.FarApart] : Ev i, Fits i := by
  have : Ev i, PhysicalCascade.cash 218.1 i < P i / 2 := by growth
  exact this.mono fun i h => ⟨scalePower_pos .., h⟩

variable [SlotSession] [Width] [PoseLine] [Intake] [Downbeat] [Prelude] [Louver] [Valve] [Echoes]

section
variable (s : Session i)

abbrev sent := (bundle s).2.1.1
abbrev gear := feed (bundle s)

def fret (t : ℝ) : fog.Raw i :=
  (spout i).reg .minus fog (resize i (sent s t) - Pre.Q i t)

def wing (k : Basin) (t : ℝ) : k.Raw i :=
  (spout i).reg .narrow k ((gear s).1.1 t - Down.Q i t)

def song (t) :=
  wing s low t + (Intake.wall s).1 t

def upper (t) :=
  (spout i).reg .wide high ((gear s).1.2 t)

def foreign (t) :=
  (spout i).pole ((gear s).2.2.2.2, (gear s).2.2.1 t) ((gear s).2.2.2.1 t)

def line (t) :=
  if t < 1 then cross i t • wing s high t + (1 - cross i t) • upper s t
  else (1 + (gear s).2.1.1 t) • (upper s t + foreign s t)

def pale : Cad (fog.Raw i) :=
  frame 0.02 0.055 fun t => fret s t + Echoes.minus i t

def plain : Cad (low.Raw i) :=
  frame 0.13 0.18 fun t => song s t + Echoes.main i t

def gray :=
  frame 0.18 (Downbeat.stop i) fun t => Down.play low i t + song s t

def bright :=
  frame (Downbeat.stop i) (Age.R.last i) fun t => line s t + (Intake.wall s).2 t

def gust : RawBell i := (Valve.minus s).wrap (P i)

def blow : RawBell i := (Valve.main s).wrap (P i)

def rate :=
  Cad.segment 1 (Age.R.last i) (gear s).2.1.1

end

abbrev cabin : Climate := ⟨blow⟩

abbrev air : ClimateLine where
  fog {j} s := (emit 0.02 0.055 (pale s) (gust s), (Root.system j).τ)
  sky s := (emit 0.13 0.18 (plain s) (blow s), (gear s).2.1.2)
  env s := ((gray s, bright s), (gear s).2.1.2.2, rate s)

/-- Equations of the writer and chamber channels. -/
structure Tune (i : ℕ) : Prop where
  pale (s : Session i) (t) : pale s t = cut 0.02 0.055 t (fret s t + Echoes.minus i t)
  plain (s : Session i) (t) : plain s t = cut 0.13 0.18 t (song s t + Echoes.main i t)
  gray (s : Session i) (t) :
    gray s t = cut 0.18 (Downbeat.stop i) t (Down.play low i t + song s t)
  bright (s : Session i) (t) :
    bright s t = cut (Downbeat.stop i) (Age.R.last i) t (line s t + (Intake.wall s).2 t)

omit [Valve] in
lemma tune [Minus] [Prelude.Notes] [Downbeat.Ready] [Oiled] [HarmonicTransfer.FarApart] :
    Ev i, Tune i := by
  filter_upwards [Pre.band, Down.band, Oiled.good] with i h j w
  have n (s : Session i) (k) : IsCad (wing s k) :=
    ((gear s).1.1.isCad.sub j.cad).map ((spout i).reg ..).continuous
  have l s : IsCad (song s) :=
    (n s low).add (Intake.wall s).1.isCad
  constructor
  · intro s
    have : IsCad (fret s) :=
      (((sent s).isCad.map (resize i).continuous).sub h.cad).map
        ((spout i).reg ..).continuous
    exact framed (this.add (Echoes.minus i).isCad)
  · intro s
    exact framed ((l s).add (Echoes.main i).isCad)
  · intro s
    exact framed ((Down.play low i).isCad.add (l s))
  · intro s
    refine framed (IsCad.add ?_ (Intake.wall s).2.isCad)
    have r : IsCad (upper s) :=
      (gear s).1.2.isCad.map ((spout i).reg ..).continuous
    have f : IsCad (foreign s) :=
      (((IsCad.const _).prod (gear s).2.2.1.isCad).prod (gear s).2.2.2.1.isCad).map
        ((w.motion.smooth.continuous.comp continuous_fst).clm_apply continuous_snd)
    exact ((cad_smul (cad_cross _) (n s high)).add
      (cad_smul ((IsCad.const _).sub (cad_cross i)) r)).splice
        (cad_smul ((IsCad.const _).add (gear s).2.1.1.isCad) (r.add f)) 1

/-!
## Physical drift license

Before writing ends the score, echo and smoother discrepancy
collapse together. After the pulse the wide and narrow polynomials
agree during crossfade; in the cavity region only the wide vent and
moving filled field are needed.

-/

open Downbeat Raw
open FrameRegistration.Raw (a regular atSmall atLarge mainSingular main rc rm)

attribute [local instance] cabin air

variable {t : ℝ}

/-! ## Before walls and valves -/

def body (s : Session i) (t : ℝ) : Field :=
  if t < stop i then Down.per i t + (wing s low t : Field) else line s t

variable [Overture]

structure Speakers (i : ℕ) : Prop where
  fret (s : Session i) {t} : t ∈ Ico 0.02 0.055 → ∀ y,
    Climate.readFog s t y = Pre.per i t y + Radio.fret s t y + gust s t y
  body (s : Session i) {t} : t ∈ main i → ∀ y,
    Climate.read s t y = Radio.body s t y + atWall (Intake.wall s) t y + blow s t y

lemma speakers [HarmonicTransfer.FarApart] [Minus] [Prelude.Notes] [Ready] [Oiled] [Echoes.Clear] :
    Ev i, Speakers i := by
  filter_upwards [tune, Echoes.Clear.minus.works, Echoes.Clear.main.works, Ready.times,
    Down.plays_low] with i h m j n d
  constructor
  · intro s t ht
    exact write ht (h.pale s t) (m t (Ico_subset_Icc_self ht)) (gust s)
  intro s t ht y
  rw [Climate.read, body, atWall]
  by_cases l : t < 0.18
  · have w : t ∈ Ico 0.13 0.18 := ⟨ht.1, l⟩
    rw [ite_eq_left l, ite_eq_left (l.trans_le n.1), ite_eq_left (l.trans_le n.1)]
    refine (write w (h.plain s t) (j t (Ico_subset_Icc_self w)) (blow s) y).trans ?_
    rw [song, SolX.add_apply, Pi.add_apply, ← add_assoc (Down.per i t y)]
  rw [ite_eq_right l, Climate.fire, Pi.add_apply]
  change (if t < stop i then (gray s t : Field) else bright s t) y + blow s t y = _
  by_cases b : t < stop i
  · rw [ite_eq_left b, ite_eq_left b, ite_eq_left b, h.gray, cut, ite_eq_left ⟨not_lt.mp l, b⟩, song,
      SolX.add_apply, SolX.add_apply, d.note, Pi.add_apply, ← add_assoc (Down.per i t y)]
  rw [ite_eq_right b, ite_eq_right b, ite_eq_right b, h.bright, cut, ite_eq_left ⟨not_lt.mp b, ht.2⟩,
    SolX.add_apply]

variable [Calendar] [Helm.Pinpoint] [FrameRegistration.Score]

structure Seats (i : ℕ) : Prop where
  fits : Fits i
  speakers : Speakers i
  pose : PoseLine.Given i
  spout : (spout i).Good
  pre : Pulse.Band i minus (Prelude.w i) (Pre.Q i) (Pre.price i)
  down : Pulse.Band i narrow (seed i) (Down.Q i) (Down.price i)
  stop : stop i ≤ 0.30
  done {t : ℝ} : Downbeat.stop i ≤ t → Down.Q i t = 0
  thin : FrameRegistration.Raw.thinness i ≤ 1 / 2
  rim : 2 ≤ rim i
  wide : rm i ≤ rc i
  near : 2 * rc i < P i / 2

namespace Seats

lemma seats [HarmonicTransfer.FarApart] [PoseLine.Charged] [Minus] [Prelude.Notes] [Ready] [Oiled]
    [Echoes.Clear] : Ev i, Seats i := by
  have j : Ev i, FrameRegistration.Raw.thinness i ≤ 1 / 2 := by growth
  have l : Ev i, 2 ≤ Raw.rim i := by growth
  have r : Ev i, rm i ≤ rc i := by growth
  have m : Ev i, 2 * rc i < P i / 2 := by growth
  filter_upwards [Radio.fits, Radio.speakers, PoseLine.Charged.good, Oiled.good,
    Pre.band, Down.band, Ready.times, Down.silent, j, l, r, m]
    with i f s p g w d n q j l r m
  exact ⟨f, s, p, g, w, d, n.2, fun ht => (q _ fun e => ht.not_gt e.2).2, j, l, r, m⟩

variable (h : Seats i)
include h

lemma spans (b : Aperture) : 2 * aperture i b ≤ Raw.rim i * aperture i b :=
  mul_le_mul_of_nonneg_right h.rim (b.aperture_pos i).le

lemma pitch {b w q c} (v : Pulse.Band i b w q c) {y}
    (hy : ‖y‖ ≤ Raw.rim i * aperture i b) (k) (j) :
    periodize (P i) (w.V t) y + ((Louver.spout i).reg b k (j - q t)) y =
      j.eval ((aperture i b)⁻¹ • y) := by
  rw [v.core t hy, (h.spout.per_reg b k (j - q t)).core hy]
  simp only [VJet.eval, map_sub, add_sub_cancel]

variable (s : Session i)

lemma minus_agreement (ht : t ∈ Ico 0.02 0.055) {y} (hy : ‖y‖ ≤ 2 * PhysicalCascade.acr 1048 i) :
    Climate.readFog s t y = atLarge i (regular (bundle s) t) y + Valve.minus s t y := by
  have k : sent s t = regular (bundle s) t := by
    refine (congrArg (·.2.1.1) ((h.pose.geared s).phase t)).trans ?_
    exact ite_eq_left ht
  have p : PhysicalCascade.acr 1048 i =
    aperture i minus := by rw [PhysicalCascade.acr, scalePower_sub]; rfl
  have l := (p ▸ hy).trans (h.spans minus)
  rw [h.speakers.fret s ht, gust, PktStream.wrap_core h.fits.pos h.fits.cost _ _
      (l.trans_lt h.pre.near), Pre.per, Pre.V, fret, k, h.pitch h.pre l, resize,
    VJet.eval_scale, smul_smul, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (minus.aperture_pos i).ne', one_mul]
  rfl

variable (ht : t ∈ main i)
include ht

private lemma one (b : t < 1) : a (bundle s) t = 1 :=
  ((h.pose.geared s).rate ⟨le_trans (by norm_num) ht.1, ht.2⟩).trans (ite_eq_left b)

private lemma speed : 1 + rate s t = a (bundle s) t := by
  rw [rate, Cad.segment_apply]
  by_cases l : t < 1
  · rw [ite_eq_right (fun g => l.not_ge g.1), h.one s ht l, add_zero]
  rw [ite_eq_left ⟨not_lt.mp l, ht.2⟩]
  rfl

variable {y : R3}

private lemma tall (b : 0.30 ≤ t) (hy : ‖y‖ ≤ 2 * rc i) :
    upper s t y = atSmall i ((gear s).1.1 t) y := by
  rw [upper, (h.spout.per_reg _ _ _).core (hy.trans (h.spans Aperture.wide))]
  exact congrFun ((h.pose.geared s).wide ht
    ((sub_lt_self _ (scalePower_pos ..)).le.trans b)) y

omit ht in
private lemma short (b : Downbeat.stop i ≤ t) (hy : ‖y‖ ≤ 2 * rm i) :
    wing s high t y = atSmall i ((gear s).1.1 t) y := by
  rw [wing, h.done b, sub_zero,
    (h.spout.per_reg _ _ _).core (hy.trans (h.spans narrow))]
  rfl

omit ht in
private lemma pole (b : ¬ t < 1) (hy : ‖y‖ ≤ 2 * rc i) :
    foreign s t y = mainSingular i (gear s) t y := by
  rw [foreign, (h.spout.per_pole _).core _ (hy.trans (h.spans Aperture.wide))]
  · simp only [mainSingular, ite_eq_right b, fitted]
  · exact (h.pose.snug s).scale.trans h.thin

/-- The wider region is read only once the secondary vent is fully on. -/
private lemma core (hy : ‖y‖ ≤ 2 * rc i)
    (n : t < Raw.wideBegin i → ‖y‖ ≤ 2 * rm i) :
    body s t y =
      a (bundle s) t • (atSmall i ((gear s).1.1 t) y + mainSingular i (gear s) t y) := by
  by_cases b : t < 1
  · rw [h.one s ht b, one_smul, mainSingular, ite_eq_left b, Pi.zero_apply, add_zero, body]
    by_cases l : t < Downbeat.stop i
    · rw [ite_eq_left l]
      exact h.pitch h.down
        ((n (l.trans (h.stop.trans_lt (transition i)))).trans (h.spans narrow)) low _
    rw [ite_eq_right l, line, ite_eq_left b, SolX.add_apply, SolX.smul_apply, SolX.smul_apply]
    by_cases r : Raw.wideBegin i ≤ t
    · rw [cross_right r, zero_smul, zero_add, sub_zero, one_smul]
      exact h.tall s ht ((transition i).le.trans r) hy
    rw [h.short s (not_lt.mp l) (n (not_le.mp r))]
    rcases le_total t 0.30 with g|g
    · rw [cross_left _ g, one_smul, sub_self, zero_smul, add_zero]
    rw [h.tall s ht g hy, ← add_smul, add_sub_cancel, one_smul]
  · have l : 0.30 ≤ t := le_trans (by norm_num) (not_lt.mp b)
    rw [body, ite_eq_right (h.stop.trans l).not_gt, line,
      ite_eq_right b, SolX.smul_apply, SolX.add_apply,
      h.tall s ht l hy, h.pole s b hy]
    rfl

omit ht in
private lemma licenses : Climate.Contract i where
  mist_core s t := PktStream.wrap_core h.fits.pos h.fits.cost (Valve.main s) t
  sky s := (h.pose.geared s).viscosity
  viscosity s := congrArg Prod.snd (h.pose.geared s).viscosity
  speed s _ := h.speed s
  minus s _ ht _ := h.minus_agreement s ht
  match_main s _ ht y hy := by
    have w : ‖y‖ ≤ 2 * rc i :=
      hy.elim (fun l => l.trans (mul_le_mul_of_nonneg_left h.wide (by norm_num))) And.right
    rw [h.speakers.body s ht, h.core s ht w (fun b => hy.resolve_right fun l => b.not_ge l.1),
      blow, PktStream.wrap_core h.fits.pos h.fits.cost _ _ (w.trans_lt h.near)]

end Seats

lemma licensed [HarmonicTransfer.FarApart] [PoseLine.Charged] [Minus] [Prelude.Notes] [Ready] [Oiled]
    [Echoes.Clear] : Climate.Licensed :=
  ⟨Seats.seats.mono fun _ => Seats.licenses⟩

end Radio

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
