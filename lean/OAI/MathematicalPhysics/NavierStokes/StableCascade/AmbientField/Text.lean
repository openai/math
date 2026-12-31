module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Theme
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.GapComposition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates

/-!
# Command text for the trial book

We pair these control histories later with carefully chosen real
versions, as the input to the atmosphere extension operators.
In symbols, with $x$ a trial, $q$ the downbeat polynomial,
$δ$ the suppressed difference, $λ$ the crossover mask, subscript
$n$ meaning resize to narrow, use

$$
  (λ(H_n(x)-q-δ), \quad (1-λ)H(x), \quad \text{child}(J(x))).
$$

Thus these are precisely the regular (two apertures) and singular
commands of the vents on trial inputs. They complement a played
downbeat. We also use

* the **nominal version** on the central trial, subtracting the
  suppression even when wide (i.e., subtracting $(1-λ)δ$ *in
  addition*, still at narrow radius);
* **turn** and **panel**, analogous for columns: turn is what would
  actually be applied, and panel includes a subtraction so it
  matches effective data at the core.

Here we price these lines on the history clock, in particular the
differences between actual and nominal. These prices will lead to
nearly the same prices for velocities — including on *arcs*, critical
even for a negligible term.

We also install the model venues' baselines: Main uses $q+δ$,
ensuring opening compatibility with the theme. Minus similarly.
These baselines are set once, even for model stages to be used
off of trial.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
open Function
open Main
open FrameRegistration (FieldsAt HighJet)

open StableCascade
open Guard (dSpan)
open ReturnCalibration Repinning Ports MovingDomain
open Coupon

section

/-!
## Suppressed histories

Main aperture, at narrow radius. Recall the ledger distinction:

* the **payload** sent for the regular jet, delivered as is for
  diagnosis;
* the **model** regular jet, used for nominal evolution.

These need not coincide even in the ideal run. Here we take their
difference, at narrow aperture, and put it into a command
history (`mist`). It is

* tiny on the full clock (`Airs`, with the early part of the history
  free);
* exact, so with it removed the payload really gives our pulse in
  the opening stretch.

Also linear solver columns have a payload/model mismatch (diagnosis
feeds back through the repin), with a corresponding history
(`wisp`). We take one per column; this choice does not call for
additivity. They get the same suppression price because of how these
columns were issued: pin changes are not arbitrary.

We collect port charges and these suppressions together in
`Mist.Prices`.
-/

section
variable [Scale] [p : Params]

abbrev dawn : Set 𝓡 := Icc 0.13 0.30

structure PortFee [Coupon] (h j : Line) (C : ℝ) : Prop where
  reg : LineExtensionBound dial.clock h C
  out : LineExtensionBound dial.clock j C
  mute : Mute j startup

class Mist [Coupon] where
  mist : Line
  wisp : Code → Line

variable [Coupon]

namespace Mist
variable [Mist] [Downbeat]

/-- Settings for Main regular vent. Subtract at narrow aperture:
pulse plus static suppression. -/
def base := Down.q + mist

structure Veil (d h : Line) : Prop where
  loan : LineExtensionBound dial.clock d bias
  core {t} : t ∈ Guard.dSpan → FrameRegistration.resize (h t) = d t

class Prices [Repinning.Base] [Theme] : Prop where
  center : PortFee ideal.H ideal.J (tier 299)
  panel (c) : PortFee (bid c).h (bid c).j (tier 845)
  mist : Veil mist (ideal.H - ideal.model)
  wisp (c) : Veil (wisp c) (bid c).r
  dawn {t} : t ∈ dawn → FrameRegistration.resize (ideal.model t) = Down.q t + Theme.line t

end Mist

section Times
omit [Coupon]

open TwoRegionControl

omit p

lemma dSpan_eq : Guard.dSpan = Icc 0.13 Slot.last :=
  congrArg (fun a => Icc a Slot.last) (by norm_num [Guard.dStart])

lemma dawn_span : dawn ⊆ Guard.dSpan := by
  rw [dSpan_eq]
  exact Icc_subset_Icc le_rfl ((by norm_num : (0.30 : 𝓡) ≤ 1).trans Slot.one_lt_last.le)

lemma dawn_pin : dawn ⊆ Icc tUnpack tReset :=
  Icc_subset_Icc (by norm_num [tUnpack]) le_rfl

include p

lemma span_hours : Guard.dSpan ⊆ hours := by
  rw [dSpan_eq]
  exact (Icc_subset_Icc (by norm_num) le_rfl).trans Icc_subset_hours

private lemma dawn_time : dawn ⊆ swTime :=
  Icc_subset_Icc (by norm_num [tTurn]) watch.reset_back.le

end Times

private lemma veil {h : Line} (hz : Hazy dial h) : ∃ d, Mist.Veil d h := by
  have he : Repinning.narrow = FrameRegistration.rm := congrArg cpowN (by ring)
  obtain ⟨d, hd, eq⟩ := hz
  rw [he] at eq
  exact ⟨d, hd.val, fun ht => (eq ⟨span_hours ht,
    le_trans (by norm_num [Guard.dStart]) ht.1⟩).symm⟩

section Production

wvariable Voucher Airs

lemma ideal_air : Air dial ideal :=
  Airs.resident Voucher.dial_ok Voucher.pin Voucher.resident

private lemma veil_column [FarApart] {r} (h : Adjust r) : ∃ d, Mist.Veil d r := by
  cases h with
  | zero =>
    exact ⟨0, ⟨(LineExtensionBound.zero _).mono (by tfast), fun _ => map_zero _⟩⟩
  | move h h' hs _ =>
    exact veil (Airs.normalized Voucher.dial_ok h h' (le_trans (by tfast) hs))

end Production

omit [Scale] p [Coupon] in
theorem issueMist [HarmColAlgebra] [HarmColShift] :
    WStep (FarApart Voucher Airs Theme.Song) (Mist : Mist.Prices) := by
  filter_upwards with p
  intros
  obtain ⟨d, hd⟩ := veil ideal_air.haze
  choose a ha using fun c => veil_column (Voucher.adjust c)
  let m : Mist := ⟨d, a⟩
  refine ⟨m, ⟨⟨ideal_air.reg.val, ideal_air.out.val, ideal_air.mute⟩, ?_, hd, ha, ?_⟩⟩
  · intro c
    have h := (Voucher.fee c).bill
    exact ⟨h.h.val, h.j.val, h.mute⟩
  · intro t ht
    rw [ideal_air.main t (dawn_time ht), ← Theme.Song.plays ht.1]
    exact Aperture.resize_encode .narrow _

variable [Repinning.Base] {x : Repinning.Pack}

/-- The regular input in a trial, on the quiet part of the pin. -/
lemma stamp_pin [Pillar] (h : Stamp x) :
    EqOn x.H ideal.H (Icc TwoRegionControl.tUnpack TwoRegionControl.tReset) := fun _ ht =>
  congrArg (_ + ·) ((h.quiet ht).trans (Pillar.stamp.quiet ht).symm)

lemma stamp_drop (h : Stamp x) :
    PortFee (x.H - ideal.H) (x.J - ideal.J) (error 971) := by
  rw [Pack.H, Pack.H, Pack.J, Pack.J, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  have t := Change.price h
  exact ⟨t.h.val, t.j.val, t.mute⟩

namespace Mist
variable [Mist] [Downbeat] [Theme] [Prices]

lemma stamp_fee [FarApart] (h : Stamp x) : PortFee x.H x.J (tier 299) := by
  have d := stamp_drop h
  have i := Prices.center
  have s : error 971 ≤ tier 299 := by tfast
  rw [← sub_add_cancel x.H ideal.H, ← sub_add_cancel x.J ideal.J]
  exact ⟨(d.reg.mono s).add_same i.reg, (d.out.mono s).add_same i.out, fun t ht he => by
    rw [Pi.add_apply, d.mute t ht he, i.mute t ht he, add_zero]⟩

variable [Pillar]

/-- The discrepancy here is exactly the theme. -/
lemma opening (h : Stamp x) {t} (ht : t ∈ dawn) :
    FrameRegistration.resize (x.H t) - base t = Theme.line t := by
  rw [stamp_pin h (dawn_pin ht), base, Pi.add_apply, ← Prices.mist.core (dawn_span ht),
    Pi.sub_apply, map_sub, Prices.dawn ht]
  abel

end Mist

end

/-! ## The text and its credits -/

variable [Scale] [p : Params]

abbrev Trio (J : Type) := J × J × J

abbrev Text := 𝓡 → Trio FieldsAt

namespace Text

def insert (d : Line) : Text := fun t => (d t, 0, 0)

def lines (base h j : Line) : Text := fun t =>
  (mix t • (FrameRegistration.resize (h t) - base t), (1 - mix t) • h t, child j t)

variable [Coupon]

def turn (c : Code) := lines 0 (bid c).h (bid c).j

open Mist
variable [Mist]

def panel (c : Code) := turn c - insert (wisp c)

variable [Downbeat] [Repinning.Base]

def trial (x : Repinning.Pack) := lines base x.H x.J

def nominal := trial ideal - insert (fun t => (1 - mix t) • mist t)

end Text

variable [Coupon]

abbrev paid (w : Text) (a : ℝ) := LineExtensionBound dial.clock w a

def melody [Theme] := Text.insert Theme.line

/-! ### Pricing -/

private lemma paid_insert {a} {f : Line} (h : LineExtensionBound dial.clock f a) :
    paid (Text.insert f) a :=
  (h.prod ((LineExtensionBound.zero _).prod (LineExtensionBound.zero _))).mono (by simp [h.nonneg])

section
variable [Pillar] [FarApart]

lemma lineExtensionBound_easy {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {f : 𝓡 → X} (h : Regular f) {r a : ℝ} (hj : ∀ t, JetBound {v | ‖v‖ ≤ r} f t a)
    (hr : sharpMargin ≤ r) :
    LineExtensionBound dial.clock f a :=
  Pillar.dial_ok.smooth_lineExtensionBound (h.mono (subset_univ _)) fun t ht =>
    (hj t).mono_set fun _ hv => le_trans hv
      ((mul_le_of_le_one_left sharpMargin_pos.le (reach_le_one ht)).trans hr)

private lemma mix_lineExtensionBound : LineExtensionBound dial.clock mix 1 :=
  lineExtensionBound_easy MixLaw.reg MixLaw.jet (by tfast)

private lemma other_lineExtensionBound : LineExtensionBound dial.clock (fun t => 1 - mix t) 1 :=
  ((LineExtensionBound.const _ 1).mono (by simp)).sub_same mix_lineExtensionBound

private lemma paid_lines [HarmColShift] {b h j : Line} {a : ℝ} (p : PortFee h j a)
    (hb : LineExtensionBound dial.clock b a) : paid (Text.lines b h j) a := by
  have small : ‖FrameRegistration.resize‖ ≤ 1 := VJet.norm_cscale_le_one (by tfast) _
  have r := (p.reg.clm FrameRegistration.resize).mono (mul_le_of_le_one_left p.reg.nonneg small)
  have n := mix_lineExtensionBound.smul (r.sub_same hb)
  have w := other_lineExtensionBound.smul p.reg
  have s := Pillar.dial_ok.child_lineExtensionBound p.out p.mute
  exact (n.prod (w.prod s)).mono (by simp)

end

open Text
open Mist

section

omit [Coupon]

private lemma lines_sub (b h j k m : Line) :
    lines b h j - lines b k m = lines 0 (h - k) (j - m) := by
  funext t
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [lines, Pi.sub_apply, Pi.zero_apply, Prod.fst_sub]
    rw [← smul_sub, sub_sub_sub_cancel_right, map_sub, sub_zero]
  · exact (smul_sub _ _ _).symm
  · change child j t - child m t = child (j - m) t
    unfold child
    split <;> simp

lemma mix_dawn {t} (ht : t ∈ dawn) : mix t = 1 :=
  MixLaw.narrow (ht.2.trans MixLaw.times.1.le)

private lemma lines_dawn (b h j : Line) {t} (ht : t ∈ dawn) :
    lines b h j t = (FrameRegistration.resize (h t) - b t, 0, 0) := by
  rw [lines, mix_dawn ht, child_before (ht.2.trans_lt (by norm_num)), one_smul,
    sub_self, zero_smul]

lemma Text.lines_wide (b h j) {t} (ht : wideBegin ≤ t) :
    lines b h j t = (0, h t, child j t) := by
  rw [lines, MixLaw.wide ht, zero_smul, sub_zero, one_smul]

end

namespace Credits

lemma quiet [Repinning.Base] [Pillar] (c) : EqOn (turn c) 0 dawn := by
  intro t ht
  rw [turn, lines_dawn _ _ _ ht, (Pillar.column c).quiet (dawn_pin ht),
    Pi.zero_apply, Pi.zero_apply, map_zero, sub_zero]
  rfl

wvariable Mist.Prices

lemma saving (c) : paid (turn c - panel c) bias := by
  rw [panel, sub_sub_cancel]; exact paid_insert (Prices.wisp c).loan

variable [Pillar]

lemma early {x} (h : Stamp x) : EqOn (trial x) melody dawn := by
  intro t ht
  rw [trial, lines_dawn _ _ _ ht, opening h ht]
  rfl

lemma dawn_nom : EqOn nominal melody dawn := fun t ht => by
  rw [nominal, Pi.sub_apply, early Pillar.stamp ht]
  simp [Text.insert, mix_dawn ht]

variable [FarApart]

lemma tiny : paid (trial ideal - nominal) bias := by
  rw [nominal, sub_sub_cancel]
  exact paid_insert ((other_lineExtensionBound.smul Prices.mist.loan).mono (one_mul _).le)

variable [HarmColShift]

lemma base [Downbeat.Ready] : LineExtensionBound dial.clock base (cap 211.5) := by
  have q := lineExtensionBound_easy Down.active.reg
    (fun t => (Down.active.jet t).mono_set (fun _ => mem_closedBall_zero_iff.mpr)) (by tfast)
  exact q.add_same (Prices.mist.loan.mono (by tfast))

lemma shift (c) : paid (turn c) (tier 845) :=
  paid_lines (Prices.panel c) ((LineExtensionBound.zero _).mono (by tfast))

lemma sleeve (c) : paid (panel c) (tier 845) := by
  rw [← sub_sub_cancel (turn c) (panel c)]
  exact (shift c).sub_same ((saving c).mono (by tfast))

lemma drop {x} (h : Stamp x) : paid (trial x - nominal) (error 971) := by
  rw [← sub_add_sub_cancel _ (trial ideal)]
  refine LineExtensionBound.add_same ?_ (tiny.mono (by tfast))
  rw [trial, trial, lines_sub]
  exact paid_lines (stamp_drop h) ((LineExtensionBound.zero _).mono (by tfast))

variable [Downbeat.Ready]

lemma arm {x} (h : Stamp x) : paid (trial x) (tier 299) :=
  paid_lines (stamp_fee h) (base.mono (by tfast))

lemma nom : paid nominal (tier 299) := by
  rw [← sub_sub_cancel (trial ideal) nominal]
  exact (arm Pillar.stamp).sub_same (tiny.mono (by tfast))

end Credits

end

/-!
## Static settings for the modeled stages

Transcribing the polynomial baselines and checking that the
through settings cancel exactly where we need pure pulses.
-/

variable [Scale] [p : Params]

open PacketTravel
open StableCascade.FrameRegistration (Tm Fields)

abbrev fogSlot : Set FrameRegistration.Tm := Ico 0.02 0.055
abbrev stage : Set FrameRegistration.Tm := Ico 0.13 Age.last

omit p

lemma fog_life : fogSlot ⊆ Age.life :=
  Ico_subset_Ico (by norm_num) (le_trans (by norm_num) Age.good.one_lt_last.le)

lemma stage_life : stage ⊆ Age.life :=
  Ico_subset_Ico (by norm_num) le_rfl

namespace Rig

/-- Main settings without clipping to the pure part. -/
class Defaults [Rig] [Coupon] [Mist] [Downbeat] : Prop where
  narrow {t} : t ∈ stage → narrowBase t = Mist.base t.col
  seed : seed = Down.wind

/-- Settings residual relative to minus seed. -/
class Suppressed [Rig] [Minus] : Prop where
  fog {t} : t ∈ fogSlot → ‖fogBase t - Pre.q t.col‖ ≤ bias

end Rig

open Hyper (projectsTo_ofScientific)

lemma stage_col {t} (ht : t ∈ stage) : t.col ∈ Guard.dSpan := by
  rw [dSpan_eq]
  exact ⟨(Hyper.projectsTo_ofScientific ..).le (during (stage_life ht)) ht.1,
    (during_slot (stage_life ht)).2⟩

lemma fog_col {t} (ht : t ∈ fogSlot) : t.col ∈ Icc 0.02 0.055 :=
  ⟨(Hyper.projectsTo_ofScientific ..).le (during (fog_life ht)) ht.1,
    (during (fog_life ht)).le (Hyper.projectsTo_ofScientific ..) ht.2.le⟩

include p

private lemma transcribe {a b : 𝓡} (l : a ≤ b) {f : Line} {d : ℝ}
    (h : NearlyInternalOn f (Icc a b)) (n : ∀ t ∈ Icc a b, ‖f t‖ ≤ d) :
    ∃ w : FrameRegistration.Fields, ‖w‖ ≤ d ∧ ∀ t ∈ Age.life, t.col ∈ Icc a b → w t = f t.col := by
  rw [← uIcc_of_le l] at *
  exact ⟨_, MCad.norm_le (fun t => (MCad.ofCurve_apply h t).symm ▸ n _ (Hyper.clipCol_mem ..)),
    fun t ht hm => MCad.traces_ofCurve h t ⟨(during ht).moderate, hm⟩⟩

/-! ### Minus -/

section
wvariable Voucher Airs NominalLaunch.Fits Chapters
variable [HarmColShift] [HarmColAlgebra]

open TwoRegionControl

private lemma pale (t) (ht : t ∈ Icc 0.02 0.055) :
    ‖resizeMinus (ideal.H t) - Pre.q t‖ ≤ bias := by
  have claim := ideal_air.minus t
    (Icc_subset_Icc (by norm_num [tGap]) (by norm_num [tLoad]) ht)
  change ‖resizeMinus (ideal.H t - Aperture.wide.encode
    (NominalLaunch.Early.base.gap t))‖ ≤ bias at claim
  have tm : t ∈ Guard.sSpan :=
    Icc_subset_Icc (by norm_num [Guard.sStart]) le_rfl ht
  rw [map_sub, NominalLaunch.Fits.gap, Chapters.minus tm] at claim
  rwa [Pre.q, ← Aperture.resize_encode]

variable [Pillar] [FarApart] [GoodMinus]

private lemma installFog :
    ∃ w : FrameRegistration.Fields, ‖w‖ ≤ cap 145.1 ∧
      (∀ t ∈ fogSlot, ‖w t - Pre.q t.col‖ ≤ bias) ∧
      ∀ {x}, Stamp x → ∀ t ∈ fogSlot, w t = resizeMinus (x.H t.col) := by
  have hr : Icc 0.02 0.055 ⊆ hours :=
    (Icc_subset_Icc (by norm_num) (le_trans (by norm_num) Slot.one_lt_last.le)).trans
      Icc_subset_hours
  have loan := ideal_air.reg.val.clm resizeMinus
  obtain ⟨w, n, eq⟩ := transcribe (by norm_num) (loan.ni.mono hr)
    (d := cap 145.1) (fun t ht => by
      rw [← sub_add_cancel (resizeMinus (ideal.H t)) (Pre.q t)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le ((pale t ht).trans (by tfast)) (Pre.q_norm t)))
  refine ⟨w, n, fun t ht => ?_, fun hx t ht => ?_⟩
  · rw [eq t (fog_life ht) (AmbientField.fog_col ht)]
    exact pale _ (fog_col ht)
  · rw [eq t (fog_life ht) (AmbientField.fog_col ht), stamp_pin hx
      (Icc_subset_Icc (by norm_num [tUnpack]) (by norm_num [tReset]) (fog_col ht))]

end

/-! ### Main -/

open Downbeat

abbrev handoff [Downbeat] := Hyper.mk stop

section
variable [Downbeat] [Downbeat.Ready]

lemma handoff_rep : handoff.ProjectsTo mark :=
  Hyper.projectsTo_mk.mpr Ready.end_represents

lemma handoff_slot : handoff ∈ Icc 0.18 0.30 := by
  rw [← Hyper.std_ofScientific, ← Hyper.std_ofScientific, mem_Icc]
  have h := Ready.times
  transfer i [h]
  exact h

lemma handoff_span : Ico 0.13 handoff ⊆ stage :=
  Ico_subset_Ico le_rfl (handoff_slot.2.trans ((by norm_num : (0.30 : Tm) ≤ 1).trans
    Age.good.one_lt_last.le))

lemma handoff_col {t} (ht : t ∈ Ico 0.13 handoff) : t.col ∈ dawn ∧ t.col ≤ mark := by
  have m := during (stage_life (handoff_span ht))
  exact ⟨⟨(Hyper.projectsTo_ofScientific ..).le m ht.1,
    m.le (Hyper.projectsTo_ofScientific ..) (ht.2.le.trans handoff_slot.2)⟩,
    m.le handoff_rep ht.2.le⟩

variable [Theme] [Theme.Schedule]

private lemma left {t} (ht : t ≤ mark) : Theme.line t = 0 := by
  obtain ⟨T, h⟩ := exists_represents t
  have l := h.min Ready.end_represents
  rw [min_eq_left ht] at l
  refine (Theme.Schedule.smooth.repOn trivial l).eq_of_eq Represents.zero ?_
  filter_upwards [Theme.Schedule.paid] with i hi
  exact of_not_not fun hn => (hi.1 hn).1.not_ge (min_le_right ..)

variable [Repinning.Base] [Coupon] [Mist] [Mist.Prices] [Pillar] [FarApart] [HarmColShift]

private lemma installMain :
    ∃ w : FrameRegistration.Fields, ‖w‖ ≤ cap 211.5 ∧
      (∀ t ∈ stage, w t = Mist.base t.col) ∧
      ∀ {x}, Stamp x → ∀ t ∈ Ico 0.13 handoff, w t = FrameRegistration.resize (x.H t.col) := by
  have hr := span_hours
  rw [dSpan_eq] at hr
  have l := Credits.base
  obtain ⟨w, n, eq⟩ := transcribe (le_trans (by norm_num) Slot.one_lt_last.le)
    (l.ni.mono hr) (fun _ ht => l.bound (hr ht))
  have here t (ht : t ∈ stage) := eq t (stage_life ht) (dSpan_eq ▸ stage_col ht)
  refine ⟨w, n, here, fun hx t ht => ?_⟩
  obtain ⟨hd, hl⟩ := handoff_col ht
  exact (here t (handoff_span ht)).trans
    (sub_eq_zero.mp ((Mist.opening hx hd).trans (left hl))).symm

end

omit [Scale] p in
theorem install [HarmColAlgebra] [HarmColShift] :
    WStep (FarApart Airs Voucher NominalLaunch.Fits Chapters GoodMinus
        Downbeat.Ready Theme.Schedule Mist.Prices Pillar)
      (Rig Rig.Ready Rig.Defaults Rig.Suppressed : Dock) := by
  filter_upwards with p
  intros
  obtain ⟨f, n, b, g⟩ := installFog
  obtain ⟨w, m, l, h⟩ := installMain
  let rig : Rig := ⟨handoff, f, w, Down.wind⟩
  exact ⟨rig, ⟨handoff_slot, Down.wind_norm, n, m⟩,
    ⟨l _, rfl⟩, ⟨b _⟩, ⟨rfl, g, h⟩⟩

/-! ### Locked on pure pulses -/

open Read FrameRegistration.Mask

section
variable [Downbeat] [Downbeat.Ready] [Repinning.Base] [Coupon] [Slate] [Vent]

lemma locked_wing [Pillar] (c : Code) {t} (ht : t ∈ Ico 0.13 handoff) :
    dBlue (draft c, 0) t = 0 := by
  rw [dBlue]
  dsimp only
  have n : (draft c).1.1 t = FrameRegistration.resize ((bid c).h t.col) :=
    (congrArg (·.1.1) (Slate.dot c t)).trans (ite_eq_left (handoff_span ht))
  rw [n, (Pillar.column c).quiet (dawn_pin (handoff_col ht).1)]
  simp

variable [Rig] [Dock]

lemma locked_main {x} (h : Stamp x) {t} (ht : t ∈ Ico 0.13 handoff) :
    blue (toSky x) t = 0 := by
  have n : (toSky x).1.1.1 t = FrameRegistration.resize (x.H t.col) :=
    (congrArg (·.1.1) (Slate.main h t)).trans (ite_eq_left (handoff_span ht))
  rw [blue, n, Dock.main h t (by rwa [Dock.stop]), sub_self, map_zero, zero_add]
  exact MCad.zero_apply _

omit [Downbeat.Ready] in
private lemma locked_minus [FrameRegistration.Rest.Law] {x} (h : Stamp x) {t} (ht : t ∈ fogSlot) :
    black (toFog x) t = 0 := by
  have n : (toFog x).1 t = x.H t.col := by
    refine (congrArg (·.2.1.1) (FrameRegistration.Rest.Law.look _ _ t)).trans ?_
    exact (ite_eq_left ht).trans ((ite_eq_left (fog_life ht)).trans ((Slate.h h).value (fog_life ht)))
  rw [black, n, Dock.fog h t ht, sub_self, map_zero]

end

private lemma silent {a d : FrameRegistration.Tm} {b : Basin} {f : FrameRegistration.Tm → b.Vel} {w}
    (h : Sound b (fun t => cut a d t (f t)) w) (q : ∀ t ∈ Ico a d, f t = 0) :
    w = 0 := by
  obtain ⟨z, e, rfl⟩ := h.wind
  have : z = 0 := by
    refine MCad.ext fun t => ?_
    rw [MCad.zero_apply, e, cut]
    exact ite_eq_right_iff.mpr (q t)
  rw [this, map_zero]

omit [Scale] p in
theorem lock :
    WStep (FarApart Downbeat.Ready Dock Report Slate FrameRegistration.Rest.Law) (: Vacuum) := by
  filter_upwards with p
  intros
  have cheap : tier 300 ≤ Budget.fee 929 := by tfast
  have pos : 0 ≤ calm := (Real.exp_pos _).le
  have off {x} (h : Stamp x) (t) (ht : t ∈ Ico 0.13 0.18) :
      blue (toSky x) t = 0 :=
    locked_main h ⟨ht.1, ht.2.trans_le handoff_slot.1⟩
  constructor
  · intro x h
    refine (Report.minus_ok _).mpr ⟨?_, fun t ht => by rw [locked_minus h ht, norm_zero]; exact pos⟩
    have l := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (Slate.norm h)).2).1).1
    exact (max_le l (by simpa only [toFog, norm_zero] using (Real.exp_pos _).le)).trans cheap
  · intro x h
    exact Prod.ext (silent (Report.fog_out _) (fun _ => locked_minus h))
      (Report.visible (toFog x))
  · intro x h
    refine (Report.main_ok _).mpr ⟨?_, ?_, fun t ht => by rw [off h t ht, norm_zero]; exact pos⟩
    · have l := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (Slate.norm h)).1).1).2
      exact (max_le l (by simpa only [toSky, norm_zero] using (Real.exp_pos _).le)).trans cheap
    · have m : (toSky x).1.2.2.2.2 = 1 := congrArg (·.2.2.2.2) (Slate.main h 0)
      rw [m, sub_self, norm_zero]
      exact zero_lt_one
  · intro x h
    have r := Report.post (toSky x)
    exact Prod.ext (silent r.sky (off h))
      (r.viscosities.trans (congrArg (·.2.1.2) (Slate.main h 0)))

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
