module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Router
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Program.Codec
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Assembling the regular command and making it a goal

1. Before the rule: nominal data, including main RT pulse and after-pulses.
2. Given a rule: make the script as the sequence of a leading command
   (obtained from the rule and the knob) followed by all the after-pulses.
   Check size, timing, and exact correspondence on the stages.
3. Convert the script to a center-jet goal for the cap engine: demand
   (base goal) plus router adjustment depending on the trial dials.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Program

open Analysis.AsymptoticField VJet MovingLoop Transfer JoinedLayer TwoRegionControl BufferedCylinder
open Set Metric
open scoped FastCol FastVJet

namespace Build

variable [Scale]

/-! ## Acceleration pulse -/

section Acceleration

open Meridian

variable [Score] [Track]

/-- Wave from the A3 acceleration track, at the track's own velocity degree. -/
abbrev accel : Wave voice := fun t => zjet (tone t)

theorem accel_note : Active ChargingGeometry.entry 0.75 accel 1 where
  reg := RegularOn.sum fun i _ => (regular_tone.apply i).smul (RegularOn.const _)
  jet t := by
    rw [inv_one]
    have h := (jet_tone t).mono_set (show closedBall 0 1 ⊆ _ from
      fun _ hx => mem_closedBall_zero_iff.mp hx)
    exact JetBound.sum zero_le_one fun i _ =>
      ((h.apply i).smul (JetBound.const _)).mono ((one_mul _).trans_le (norm_fixed_le _))
  supp {t} hn := by
    have ha : ¬ (t ≤ ChargingGeometry.entry ∨ ChargingGeometry.calm ≤ t) := by
      intro h
      exact hn (by rw [accel, off_tone h]; simp [zjet])
    push Not at ha
    exact ⟨ha.1, ha.2.trans (by norm_num [ChargingGeometry.calm])⟩

end Acceleration

/-! ## Calculus of consecutive lines of the script

A line is active between two (ordered) times. Adding adjacent lines
gives a longer one. On an individual stage one hears only the corresponding
line: the activity condition actually blanks out collars too, by
`Active.supp_ball` (using near-internal Taylor control).
-/

variable [Capacity]

private structure Line (a b : 𝓡) (u : Wave degree) : Prop where
  note : Active a b u cost
  order : a ≤ b

private theorem Line.add {a b c : 𝓡} {u v : Wave degree}
    (hu : Line a b u) (hv : Line b c v) : Line a c (u + v) :=
  ⟨hu.note.join hv.note hu.order hv.order, hu.order.trans hv.order⟩

variable [p : Params]

/-- Promotion to script normalization. -/
def lift {d} (u : Wave d) : Wave degree := (enlarge d degree) ∘ u

private theorem promote [HarmColShift] {a b} {d} {u : Wave d} {L L' : ℝ}
    (h : Active a b u L) (bound : max 1 ‖Rc‖ ^ d * L ≤ L') :
    Active a b (lift u) L' := by
  refine h.clm (enlarge ..) ?_ ?_
  · exact (le_mul_of_one_le_left h.nonneg (one_le_pow₀ (le_max_left ..))).trans bound
  · exact (mul_le_mul_of_nonneg_right (norm_enlarge ..) h.nonneg).trans bound

/-- Residual from time `a` on, including the collar. -/
private def Runs (w : Wave degree) (a : 𝓡) (u : Wave degree) : Prop :=
  ∀ ⦃s t : 𝓡⦄, a ≤ t → ‖s - t‖ < Slot.tiny → w s = u s

variable [FarApart]

section

variable {a b d : 𝓡} {u v w : Wave degree}

private theorem Line.zero (h : Line a b u) {s t} (ht : t ∉ Ioo a b)
    (hst : ‖s - t‖ < Slot.tiny) : u s = 0 := by
  by_contra hn
  refine ht (h.note.supp_ball hn ?_)
  rw [mem_ball, dist_comm, dist_eq_norm]
  exact hst.trans (by tfast)

private theorem Runs.advance (h : Runs w a (u + v)) (hu : Line a b u) :
    Runs w b v := by
  intro s t ht close
  rw [h (hu.order.trans ht) close, Pi.add_apply, hu.zero (fun g => ht.not_gt g.2) close, zero_add]

omit [FarApart] in
private theorem Runs.last (h : Runs w a u) {s} (hs : s ∈ ChamberSolution.after a) : w s = u s :=
  hs.elim (fun g => h g (by rw [sub_self, norm_zero]; exact Real.exp_pos _)) (h le_rfl)

private theorem Runs.read [Script] [Capacity.PortLaw] [HarmColShift]
    {c} {f : Wave 2} (h : Runs (port c) a (lift f + v))
    (hv : Line b d v) {s} (hs : s ∈ HyperfiniteJoining.stage a b) :
    play c s = ceval (f s) := by
  obtain ⟨t, ⟨lo, hi⟩, close⟩ := hs
  funext x
  rw [play, h lo close, Pi.add_apply, hv.zero (fun g => hi.not_gt g.1) close, add_zero]
  exact eval_enlarge two_le_degree ..

end

/-! ## After-pulses -/

section

variable [HarmColShift]

private theorem line₁ [Signal] [SignalOK] :
    Line tBack tEnd (lift Signal.after) :=
  ⟨promote (SignalOK.after.widen back_lt.le le_rfl) (by tfast), back_end.le⟩

private theorem line₂ [Tip.Cmd] [Tip.CmdLaw] {c : Tip.Ctrl} (hc : c.Good) :
    Line tEnd Slot.flip (lift (Tip.Cmd.wave c)) :=
  ⟨promote (Tip.CmdLaw.active hc) (by tfast), Slot.flip_gap.1.le⟩

private theorem line₃ [FoldingLayer.Cmd] [FoldingLayer.CmdLaw] :
    Line Slot.flip ChargingGeometry.entry (lift FoldingLayer.Cmd.wave) :=
  ⟨promote FoldingLayer.CmdLaw.active (by tfast), sub_le_self _ (cpowN_pos _).le⟩

private theorem line₄ [Score] [Track] [MovingLoop.Ready] :
    Line ChargingGeometry.entry 0.75 (lift accel) := by
  refine ⟨promote accel_note ?_, by norm_num [ChargingGeometry.entry]⟩
  rw [mul_one]
  exact (pow_le_pow_right₀ (le_max_left ..) Ready.bound).trans (by tfast)

end

section Compose

variable [Signal] [Tip.Cmd] [FoldingLayer.Cmd] [Score] [Track]

/-- After-pulses: rest of the unwinding, Tip, Fold, acceleration. -/
abbrev after (c : Tip.Ctrl) :=
  lift Signal.after + (lift (Tip.Cmd.wave c) + (lift FoldingLayer.Cmd.wave + lift accel))

/-- Records that the nominal after-part is this specific sequence of pulses. -/
class Backing [Nominal] : Prop where
  eq : Nominal.afterRun = after

variable [Tip.CmdLaw]

omit [FarApart] in
private theorem after_trim [Tip.CtrlAPI] {c : Tip.Ctrl} (hc : c.Good) (t)
    (h : after c t ≠ after 0 t) : t ∈ Ioo 0.37 Slot.flip := by
  by_contra hn
  have hz : Tip.Ctrl.Good 0 := Tip.CtrlAPI.box.zero
  apply h
  simp only [after, Pi.add_apply, Build.lift, Function.comp_apply,
    (Tip.CmdLaw.active hc).eq_zero hn, (Tip.CmdLaw.active hz).eq_zero hn]

variable [HarmColShift]

private theorem after_near {c : Tip.Ctrl} (hc : c.Good) :
    Near (after c) (after 0) := by
  intro t
  simp only [after, Pi.add_apply, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub,
    Build.lift, Function.comp_apply, ← map_sub]
  refine ((enlarge ..).le_opNorm _).trans ?_
  exact (mul_le_mul (norm_enlarge ..) (Tip.CmdLaw.near hc t) (norm_nonneg _) (by tfast)).trans
    (by tfast)

variable [SignalOK] [FoldingLayer.CmdLaw] [MovingLoop.Ready]

private theorem line_rest {c : Tip.Ctrl} (hc : c.Good) :
    Line tBack 0.75 (after c) :=
  line₁.add ((line₂ hc).add (line₃.add line₄))

/-! ## Nominal data -/

variable [Percent] [Return.Site]

private abbrev nominal : Nominal where
  main := Signal.before
  launch := Signal.launch
  afterRun := after
  fade := Signal.shutter
  gamma t := 1 - Signal.dip t * Percent.frac
  dip := Signal.dip
  shore := Return.Site.shore

variable [Tip.CtrlAPI]

private theorem proper : letI := nominal; Proper := letI := nominal; {
  birth := SignalOK.lt_launch
  rest := SignalOK.head_room
  main := SignalOK.head.weaken (by tfast)
  pulse := promote SignalOK.head (by tfast)
  after_active hc := (line_rest hc).note
  after_near := after_near
  trim := after_trim
  fade t := (SignalOK.shutter_jet t).mono_set (closedBall_subset_closedBall (by tfast))
  morning h := SignalOK.shutter_one h
  fade_regular := SignalOK.shutter_regular
  fade_range := SignalOK.shutter_bound
  fade_early h := SignalOK.shutter_zero (h.trans (le_add_of_nonneg_right gap_pos.le))
  shore := Return.Site.good
}

end Compose

/-! ## The prescription -/

variable [Boxes] [Nominal] [Commission] [Transfer.Ready]

/-- The knob and the base response have common size, jet rate and window. -/
private theorem leading {c} (hc : c ∈ controlBox) : Line tEnter tBack c.lead := by
  have h : Active tEnter tBack c.knob (e 140) :=
    ⟨hc.2.1.reg,
     fun t => ((hc.2.1.jet (mem_univ t)).mono_set
       (fun _ hx => mem_closedBall_zero_iff.mp hx)).mono (by tfast),
     fun {t} hn => ⟨lt_of_not_ge fun ht => hn (hc.2.1.early ht),
       lt_of_not_ge fun ht => hn (hc.2.2 t ht)⟩⟩
  have k : Active tEnter tBack atZero (e 140) :=
    Ready.adm.active (Boxes.breeze _ Boxes.control.zero) isBox_anchor.zero
  exact ⟨(k.add h).weaken (by tfast), (watch.enter_turn.trans turn_lt_back).le⟩

variable [Signal] [Tip.Cmd] [FoldingLayer.Cmd] [Score] [Track]

private abbrev scripted : Script where
  port c := c.lead + after c.trim

variable [SignalOK] [Tip.CmdLaw] [FoldingLayer.CmdLaw] [MovingLoop.Ready] [HarmColShift]

private theorem sound : letI := scripted; Sound := by
  let := scripted
  have whole {c} (hc : c ∈ controlBox) : Line tEnter 0.75 (port c) :=
    (leading hc).add (line_rest hc.1.1)
  refine ⟨fun hc => (whole hc).note.playable le_rfl, ?_,
    fun hc => (whole hc).note.before, fun hc => (whole hc).note.after, ?_⟩
  · intro c hc t
    change ‖atZero t + c.knob t + _ - (atZero t + 0 + _)‖ ≤ _
    rw [add_zero, add_sub_add_comm, add_sub_cancel_left]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hc.2.1.norm (mem_univ t)) (after_near hc.1.1 t))
  · intro t c hd hc
    have h : Disc (fun z => (c z).lead t) :=
      (Disc.const _).add (Asymptotic.Disc.history_eval hd.snd t)
    have g := Tip.CmdLaw.rig t hd.fst.fst (fun z hz => (hc z hz).1.1)
    exact h.add ((Disc.const _).add ((g.map (enlarge ..)).add (Disc.const _)))

variable [Capacity.PortLaw] [MovingLoop.Wind] [TrackMatches]

private theorem layout : letI := scripted; OnRT ∧ OnTip ∧ OnFold ∧ OnAccel := by
  let := scripted
  have start (c : Control) : Runs (port c) tEnter (c.lead + after c.trim) :=
    fun _ _ _ _ => rfl
  have rt {c} (hc : c ∈ controlBox) := (start c).advance (leading hc)
  have tip {c} (hc : c ∈ controlBox) := (rt hc).advance line₁
  have fold {c} (hc : c ∈ controlBox) := (tip hc).advance (line₂ hc.1.1)
  have tail := line₃.add line₄
  refine ⟨⟨fun hc => (rt hc).read ((line₂ hc.1.1).add tail)⟩,
    ⟨fun hc => (tip hc).read tail⟩,
    ⟨fun hc => (fold hc).read line₄⟩,
    ⟨fun hc hs => ?_⟩⟩
  have big : p.K 1 ≤ degree :=
    le_trans ((Nat.cast_le (α := ℝ)).mp (by separate)) fits_degree
  funext x
  rw [play, ((fold hc).advance line₃).last hs, ← eval_tone]
  exact eval_enlarge (Ready.bound.trans big) ..

end Build

open Build

theorem makeNominal [HarmColShift] [Tip.CtrlAPI] :
    WStep
      (FarApart Capacity SignalOK Percent Tip.CmdLaw
        FoldingLayer.CmdLaw Track MovingLoop.Ready Return.Site)
      (Nominal Proper Reference Excursions OnShore : Backing) := by
  filter_upwards with p
  intros
  let := nominal
  exact ⟨nominal, proper, ⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ => rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩

theorem makeScript [HarmColShift] :
    WStep
      (FarApart Capacity.PortLaw SignalOK Tip.CmdLaw FoldingLayer.CmdLaw MovingLoop.Ready TrackMatches
        Boxes Backing Transfer.Ready)
      (Script Sound Programmed OnRT OnTip OnFold : OnAccel) := by
  filter_upwards with p
  intros
  let := scripted
  obtain ⟨a, b, c, d⟩ := layout
  exact ⟨scripted, sound, ⟨fun _ => by rw [Backing.eq]; rfl⟩, a, b, c, d⟩

/-! ## The goal in bore units -/

open scoped FastPack

section
variable [Scale] [Params] [Capacity] [Script]

/-- The bore problem indeed specifies this program, at the corresponding time
and accounting for the terminal velocity units. -/
class Tunes [Router] [ElasticDrive.Demand] : Prop where
  tweak_zero : Router.tweak 0 = 0
  read {c} (hc : c ∈ controlBox) (l t) (ht : t ∈ timeTile.dom) :
    cre ((ElasticDrive.Demand.target + Router.tweak c) l t) =
      (emissionTimescale * Rc)⁻¹ * observe degree (ceval (port c (t / emissionTimescale))) 0 l

private def target (p : Control) (t : 𝓡) := port p (t / emissionTimescale)

variable [Sound]

private theorem goal (c : Codec) {p} (hp : p ∈ controlBox) :
    writeGoal (target p) ∈ Cap.goalBox .narrow ∧ Written (target p) := by
  have h := Sound.playable hp
  apply c.writes .narrow (A := cost) _ _ (by tfast) (by tfast)
  · exact h.reg.after (by simp only [div_eq_mul_inv]; fun_prop)
  · intro t _
    unfold target
    simp only [div_eq_inv_mul]
    refine (h.jet _).comp_linear (x := t) (emissionTimescale⁻¹ • ContinuousLinearMap.id _ _) ?_
    intro v hv
    show ‖emissionTimescale⁻¹ • v‖ ≤ step
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by tfast)

private theorem tune [Boxes] (c : Codec) :
    ∃ _ : ElasticDrive.Demand, ∃ _ : Router, ∃ _ : RouterLaw, Tunes := by
  let f (p : Control) := writeGoal (target p)
  have rig : RigOn f controlBox := fun _ hd h =>
    c.disc (fun z hz => (goal c (h z hz)).2) (fun _ => Sound.rig _ hd h)
  have h0 := goal c Boxes.control.zero
  let demand : ElasticDrive.Demand := ⟨f 0, h0.1⟩
  let router : Router := ⟨fun p => f p - f 0⟩
  have law : RouterLaw := by
    refine ⟨?_, fun _ hd hr => (rig hd hr).sub (Disc.const _)⟩
    intro p hp
    have h := goal c hp
    exact ⟨c.variation h.2 h0.2 (fun _ => Sound.near hp _),
      (Cap.goalBox_narrow _ ((Cap.goal_box _).sub h.1 h0.1)).2⟩
  refine ⟨demand, router, law, ⟨sub_self (f 0), fun {p} hp l t ht => ?_⟩⟩
  change cre ((f 0 + (f p - f 0)) l t) = _
  rw [add_sub_cancel]
  exact (goal c hp).2.read l ht

end

theorem makeDemand [HarmTheory] [HarmColRecovery] :
    WStep (FarApart Sound Boxes) (ElasticDrive.Demand Router RouterLaw : Tunes) := by
  filter_upwards with p
  intros
  obtain ⟨c⟩ := codec
  exact tune c

end HarmonicTransfer.Program

end

end OAI.MathematicalPhysics.NavierStokes
