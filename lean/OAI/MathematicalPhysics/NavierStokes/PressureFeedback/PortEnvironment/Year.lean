module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Return
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Forecast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Launch timeline

Timing facts for the dial and motion clock at each launch.
For each of these right inversions:

    onset < entry(start-node gate) ≪ pin ≪ activate ≪ 0.37

Here ≪ means a gap in time (`Before`). The motion clock covers
from onset through 1. Pinning reaches through the entry gate
with ample room; we can invoke forecasts from the play. Each
launch has its own activation date, after pin with ample room:
a useful threshold for support or early-silence constraints.

* Date gaps, robust to tiny errors
* Nesting, clock windows, chronology
* Forecasts
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Ports Set
open LaunchDepth (Track)
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Dates Signal Appointment PaidOK paid cut schedWidth)
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Date comparisons -/

/-- Well-separated dates. -/
def Before (x y : 𝓡) := x < y ∧ BufferedCylinder.schedWidth ≤ ‖y - x‖

namespace Before

variable {x y z : 𝓡}

lemma iff : Before x y ↔ ¬ Fringe BufferedCylinder.schedWidth y x := by simp [Before, Fringe]

lemma left (h : Before y z) (a : Fringe BufferedCylinder.schedWidth x y) : Before x z :=
  iff.mpr fun b => iff.mp h (b.trans a)

lemma right (h : Before x y) (a : Fringe BufferedCylinder.schedWidth y z) : Before x z :=
  iff.mpr fun b => iff.mp h (a.trans b)

lemma trans (h : Before x y) (k : Before y z) : Before x z :=
  h.right (.le k.1.le)

lemma midpoint (h : Before x y) : Before x ((x + y) / 2) ∧ Before ((x + y) / 2) y := by
  have b : BufferedCylinder.schedWidth ≤ ‖(y - x) / 2‖ := by rw [norm_div]; simpa using h.2
  refine ⟨⟨left_lt_add_div_two.mpr h.1, ?_⟩, ⟨add_div_two_lt_right.mpr h.1, ?_⟩⟩
  · rwa [show (x + y) / 2 - x = (y - x) / 2 by ring]
  · rwa [show y - (x + y) / 2 = (y - x) / 2 by ring]

end Before

section
variable [FarApart] {c : LaunchDepth.Track} {W ε : ℝ}

lemma gate_before (g : Timed c W ε) {i j} (hij : i < j) (hj : j ≤ c.m) :
    Before (c.gate i) (c.gate j) := by
  refine ⟨g.laws.gate_lt hij hj, ?_⟩
  rw [g.laws.norm_gate hij hj, g.speed]
  tfast

end

section Compare
variable {c : LaunchDepth.Track} {i : ℕ}
variable {x y t : 𝓡}

lemma path : t ∈ (LaunchDepth.Track.path c) i ↔ Fringe collar (c.start i) t :=
  mem_thicken_Ici' (Real.exp_pos _)

lemma suffixBand : t ∈ (LaunchDepth.Track.suffixBand c) i ↔ Fringe collar (c.gate i) t :=
  mem_thicken_Ici' (Real.exp_pos _)

lemma toGate : t ∈ (LaunchDepth.Track.toGate c) i ↔ Fringe collar t (c.gate i) :=
  mem_thicken_Iic' (Real.exp_pos _)

lemma after : t ∈ StressInverse.after y ↔ Fringe (Real.exp (-p.B 302.5)) y t :=
  Fringe.rev.symm

variable [FarApart]

omit [Scale] in
lemma snow : collar < BufferedCylinder.schedWidth := by tfast

lemma tick_lt : ‖StressInverse.tick‖ < collar := by tfast

lemma tick₃ (x : 𝓡) : Fringe collar (x + 3 * StressInverse.tick) x := by
  apply Fringe.ball
  rw [add_sub_cancel_left, norm_mul]
  simpa using tick_lt

lemma snow_after (h : t ∈ StressInverse.after y) : Fringe collar y t :=
  (after.mp h).weaken (by tfast)

/-- A gap survives adding a tick to the left date. -/
lemma Before.tick (h : Before x y) : Before (x + StressInverse.tick) y :=
  h.left (.ball (by rw [add_sub_cancel_left]; exact tick_lt.trans snow))

end Compare

/-! ## Nesting of launch dials -/

namespace Launch

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

lemma step₂ [FarApart] : Duo.dial.Sub Proto.dial where
  stop := le_rfl
  beacon := (col_lt (cpowN_pos _).le (by simp only [dial, light]; trop [])).le
  load := by simp only [dial, shade, light]; tfast

variable [Encore] [Act]

abbrev entry (L : Launch) := L.track.gate L.node
abbrev pin (L : Launch) := t1.gate L.pinGate

section

variable [GridOK]

lemma n_to_p : nodeN < nodeP := GridOK.nj.trans GridOK.jp

lemma star_to_p : nodeStar < nodeP := GridOK.star_n.trans n_to_p

private lemma q_to_p : nodeQ < nodeP := GridOK.q_act.trans (GridOK.act_star.trans star_to_p)

lemma p_to_e : nodeP < nodeE := GridOK.p_act.trans (GridOK.act_d.trans GridOK.de)

lemma stepP [FarApart] : Strip.dial.Sub Duo.dial where
  beacon := le_rfl
  load := le_rfl
  stop := add_le_add_left (gate_before GridOK.timed₁ p_to_e GridOK.e.lt.le).1.le _

lemma stepK [FarApart] : K.dial.Sub Strip.dial where
  stop := add_le_add_left (gate_before GridOK.timed₁ q_to_p GridOK.nodeP_near.lt.le).1.le _
  beacon := (col_lt (cpowN_pos _).le (by simp only [dial, light]; trop [])).le
  load := by simp only [dial, shade, light]; tfast

end

/-! ## Clock and dates -/

variable (L : Launch) {t y : 𝓡}

omit [Act] [Encore] in
lemma dial_pin : L.dial.pin = Icc (0.004 : 𝓡) L.pin :=
  congrArg _ (add_sub_cancel_right ..)

lemma final (ht : t ∈ L.clock.dom) (hy : y ∈ hours) (le : t ≤ y) : y ∈ L.clock.dom :=
  ⟨hy, path.mpr ((path.mp ht.2).trans_le le)⟩

lemma connected : L.clock.dom.OrdConnected := hours_ord.inter (LaunchDepth.Track.ord_path L.track _)

def roll : SupplementaryPaths.Roll := ⟨L.track, L.node⟩

def aperture : Launch → ℝ
  | .K => encoreW
  | _ => BufferedCylinder.aperture

def cost : Launch → ℝ
  | .K => 1
  | _ => BufferedCylinder.scoreErr

section
variable [GridOK]

lemma timed : Timed L.track L.aperture L.cost := by
  cases L
  case K => exact GridOK.timed₂
  all_goals exact GridOK.timed₁

lemma node_entry : 0 < L.node ∧ L.node < L.track.m := by
  cases L
  case K => exact ⟨GridOK.v.pos, GridOK.v.lt⟩
  case Strip => exact ⟨GridOK.star.pos, GridOK.star.lt⟩
  all_goals exact ⟨GridOK.n.pos, GridOK.n.lt⟩

lemma onset_entry : L.onset < L.entry :=
  L.timed.laws.start_lt L.node_entry.2.le

variable [Calendar] [Routes]

lemma roll_ok : L.roll.OK L.aperture L.cost := by
  have h := L.node_entry.2.le
  cases L
  case K => exact SupplementaryPaths.Roll.ok₂ h
  all_goals exact SupplementaryPaths.Roll.ok₁ h

lemma lower (ht : t ∈ L.clock.dom) : 0.28 < t :=
  L.roll_ok.season.margin L.roll_ok.le ht.2

lemma onset_mem : L.onset ∈ L.clock.dom :=
  L.roll_ok.piece_screen (L.roll_ok.start_piece le_rfl)

lemma final_of_le (hl : L.onset ≤ t) (hr : t ≤ 1) : t ∈ L.clock.dom :=
  L.final L.onset_mem (hours_ord.out L.onset_mem.1 one_mem_hours ⟨hl, hr⟩) hl

end

/-- Width separation exponent. -/
def gap : Launch → ℚ
  | .K => 660
  | .Ghost | .Proto => 326
  | .Duo | .Strip => 350

section
variable [GridOK]

lemma pin_entry :
    0 < L.pinGate ∧ L.pinGate < t1.m ∧ nodeH < L.pinGate := by
  have a := GridOK.hq.trans q_to_p
  have e : 0 < nodeE ∧ nodeE < t1.m ∧ nodeH < nodeE :=
    ⟨GridOK.e.pos, GridOK.e.lt, a.trans p_to_e⟩
  cases L
  · exact e
  · exact e
  · exact e
  · exact ⟨GridOK.nodeP_near.pos, GridOK.nodeP_near.lt, a⟩
  · exact ⟨GridOK.q.pos, GridOK.q.lt, GridOK.hq⟩

variable [BufferedCylinder.Dates] [Calendar]

lemma pin_time :
    t1.gate L.pinGate ∈ Ioo (0.30 : 𝓡) 0.31 := by
  have hp := L.pin_entry
  have hm : t1.gate nodeH = (0.30 : 𝓡) := Dates.gate_mark
  refine ⟨hm ▸ GridOK.timed₁.laws.gate_lt hp.2.2 hp.2.1.le, Calendar.one.before ?_⟩
  exact subset_thicken (Real.exp_pos _) (GridOK.timed₁.laws.gate_lt hp.2.1 le_rfl).le

variable [FarApart]

lemma dial_ok : L.dial.OK where
  stop := by
    have hp := L.pin_time
    refine ⟨le_trans ((show (0.29 : 𝓡) < 0.30 by norm_num).trans hp.1).le ?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (cpowN_pos _).le)
    · suffices h : (0.31 : 𝓡) + 2 * spacer < 0.36 from
        le_trans (add_le_add_left hp.2.le _) h.le
      rw [← lt_sub_iff_add_lt']
      apply col_lt (by norm_num)
      rw [norm_mul, norm_cpowN]
      norm_num
      exact p.S_pos _
  pos := cpowN_pos _
  beacon := by cases L <;> simp only [dial, light, norm_cpowN] <;> trop []
  load := by cases L <;> simp [dial, light, shade] <;> tfast

lemma dial_span (t : 𝓡) :
    L.dial.span t < reach t / Real.exp (p.B L.gap) := by
  apply (L.dial_ok.span_le _).trans_lt
  cases L <;> simp only [dial, light, gap, norm_cpowN] <;> trop [reach_pos t]

lemma dial_brief (ht : t ∈ hours) :
    L.dial.span t < Real.exp (-p.B L.gap) := by
  apply (L.dial_span _).trans_le
  rw [div_eq_mul_inv, Real.exp_neg]
  exact mul_le_of_le_one_left (inv_nonneg_of_nonneg (Real.exp_pos _).le) (reach_le_one ht)

lemma clock_ok : L.clock.OK := L.dial_ok.screen _ _

lemma entry_pin : Before L.entry L.pin := by
  cases L
  case K =>
    have a := gate_before GridOK.timed₂ (j := t2.m) GridOK.v.lt le_rfl
    refine a.right (.le ?_)
    rw [GridOK.finish₂]
    exact (GridOK.neck_lt.trans ((by norm_num : (0.295 : 𝓡) < 0.30).trans K.pin_time.1)).le
  case Strip =>
    exact gate_before GridOK.timed₁ star_to_p GridOK.nodeP_near.lt.le
  all_goals
    exact gate_before GridOK.timed₁ (n_to_p.trans p_to_e) GridOK.e.lt.le

lemma onset_pin : Before L.onset L.pin :=
  L.entry_pin.left (.le L.onset_entry.le)

lemma on_pin (ht : 0.28 ≤ t)
    (h : t ∈ (LaunchDepth.Track.toGate L.track) L.node) : t ∈ L.dial.pin := by
  rw [dial_pin]
  exact ⟨le_trans (by norm_num) ht, (L.entry_pin.left ((toGate.mp h).weaken snow.le)).1.le⟩

variable [Routes]

/-- Pin includes all needed virtual windows at this launch. -/
lemma pinned {i} (hi : i ≤ L.track.m) :
    (LaunchDepth.Track.path L.track) i ∩ (LaunchDepth.Track.toGate L.track) L.node ⊆ L.dial.pin :=
  fun _ hx => L.on_pin (L.roll_ok.season.margin hi hx.1).le hx.2

lemma pin_mem : L.pin ∈ L.clock.dom :=
  L.final_of_le L.onset_pin.1.le (L.pin_time.2.le.trans (by norm_num))

end

section

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [BufferedCylinder.PaidOK]

omit [Act] [Encore] [BufferedCylinder.Hall] in
lemma mid_paid : Before BufferedCylinder.paid ((BufferedCylinder.paid + BufferedCylinder.cut) / 2) ∧
    Before ((BufferedCylinder.paid + BufferedCylinder.cut) / 2) BufferedCylinder.cut :=
  Before.midpoint ⟨PaidOK.cut, PaidOK.gap⟩

variable [GridOK] [BufferedCylinder.Dates] [FarApart]

lemma activation :
    Before L.pin L.activate ∧ Before L.activate 0.37 := by
  have later (g : ℕ) (h : g ≤ t1.m) : Before (t1.gate g) 0.37 :=
    mid_paid.1.trans mid_paid.2
      |>.right (.le PaidOK.before.le)
      |>.left (.le ((Dates.gate_le h).trans PaidOK.after.le))
  cases L
  case K =>
    exact ⟨gate_before GridOK.timed₁ GridOK.q_act GridOK.actQ.lt.le, later _ GridOK.actQ.lt.le⟩
  case Strip =>
    exact ⟨gate_before GridOK.timed₁ GridOK.p_act GridOK.actP.lt.le, later _ GridOK.actP.lt.le⟩
  all_goals
    exact ⟨mid_paid.1.left (.le
      ((Dates.gate_le GridOK.e.lt.le).trans PaidOK.after.le)),
      mid_paid.2.right (.le PaidOK.before.le)⟩

variable [Calendar] [Routes]

lemma act_mem : L.activate ∈ L.clock.dom :=
  L.final_of_le (L.onset_pin.trans L.activation.1).1.le
    (L.activation.2.1.le.trans (by norm_num))

end

/-! ## Purchasing forecasts

Consequences of the pinning hypotheses in invoking a launch.
-/

open Repinning

variable [Base] [Return.Baseline] [Weather]

lemma forecasts : Forecasts L.track := by
  cases L
  case K => exact Weather.two
  all_goals exact Weather.one

variable [GridOK] [Calendar] [Routes] [BufferedCylinder.Dates] [FarApart]
variable {d : Dial} {x : Pack}
variable (hd : d.OK) (back : L.dial.Sub d) (hp : Pin d x) (fee : Cheap d x)

include back hp

lemma early : EarlyPlay L.track L.node x :=
  L.forecasts.earlyPlay hp L.roll_ok.le ((L.pinned (Nat.zero_le _)).trans back.pin)

lemma forecast : Forecast L.track L.node x :=
  L.forecasts.forecast L.roll_ok.le (L.early back hp)

include hd fee

lemma fair {i} (hi : i ≤ L.node) :
    Fair d (patch (LaunchDepth.Track.path L.track i)) (x.shorter L.track i) (Return.fee 300) :=
  L.forecasts.fair hd fee L.roll_ok.le (L.early back hp) hi

end Launch
end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
