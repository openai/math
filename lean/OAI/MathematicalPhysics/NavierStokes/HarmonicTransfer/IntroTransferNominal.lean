module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CtrlDefs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastVJet

namespace TwoRegionControl

open Program

variable [Scale] [Params]

/-- Side region available as observation input. Contains, e.g., a fixed
cube in side units. -/
def deck : Set AsymptoticVector3 := {x | ‖ofSide x‖ = ‖rSide‖}

theorem swBall_sub : swBall ⊆ deck :=
  fun _ hx => Assembly.norm_of_disk (mem_ball_zero_iff.mp hx)

def DeckDist (b b' : Wind) (δ : ℝ) : Prop :=
  ∀ t ∈ swTime, ∀ x ∈ deck, ‖b t x - b' t x‖ ≤ δ

theorem DeckDist.breezeDist {b b' : Wind} {δ : ℝ} (h : DeckDist b b' δ) : BreezeDist b b' δ :=
  fun t ht x hx => h t ht x (swBall_sub hx)

variable [Capacity]

/-- Allowed rule in transfer theorem. Compared to `Admissible`, no need for
disc-preserving response or special timing of command variations. Also the
wind may be read on the whole deck. -/
structure Operational (r : Rule) (l : Shore) : Prop where
  recodes : Recodes r.recode l
  active {b a} : Breeze b → a ∈ anchorBox →
    Active tEnter tBack (r.respond b a) (e 140)
  lip {b b' a a' δ} : Breeze b → Breeze b' → a ∈ anchorBox → a' ∈ anchorBox →
    DeckDist b b' δ → ‖a - a'‖ ≤ δ →
    ∀ t, ‖r.respond b a t - r.respond b' a' t‖ ≤ pe 5 * δ

theorem Admissible.operational [FarApart] {r : Rule} {l : Shore} (h : Admissible r l) :
    Operational r l where
  recodes := h.recodes
  active := h.active
  lip hb hb' ha ha' hw hδ t := (h.lip hb hb' ha ha' hw.breezeDist hδ t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by separate)) ((norm_nonneg _).trans hδ))

end TwoRegionControl

namespace Transfer

open Program TwoRegionControl

variable [Scale] [Params]

/-- A pause width for the pure main program. -/
abbrev upbeatPad := (power 212)⁻¹

theorem upbeatPad_pos : 0 < upbeatPad := inv_pos.mpr (cpowN_pos _)

variable [Capacity]

/-- Data fixed in advance along with the geometry and schedule, **before**
the rule or matching is considered. -/
class Nominal where
  /-- Low-degree pure main motion during shear; normalized at radius 1. -/
  main : Wave 2
  /-- Time of activation of the layer. -/
  launch : 𝓡
  /-- Rest of the prescribed program (normalized at radius Rc), as a
  function of the adjustment knobs for packing (trims). -/
  afterRun : Tip.Ctrl → Wave degree
  /-- Fade the emission in, for exterior readings. -/
  fade : 𝓡 → 𝓡
  /-- String multiplier. -/
  gamma : 𝓡 → 𝓡
  /-- Modulation profile. -/
  dip : 𝓡 → 𝓡
  shore : Shore

/-- Rule input. -/
class Commission where
  rule : Rule

variable [Nominal]

abbrev upbeatStart := Nominal.launch + upbeatPad

/-- Nominal main raised to the port degree and renormalized at `Rc`.
Also `Program.enlarge` applied pointwise. -/
def raised : Wave degree := fun t =>
  VJet.ccut degree (VJet.cscale Rc (Nominal.main t))

/-- Nominal data constraints. -/
class Proper : Prop where
  birth : 0.29 < Nominal.launch
  rest : upbeatStart < tReset - upbeatPad
  main : Active upbeatStart (tReset - upbeatPad) Nominal.main (e 210)
  pulse : Active upbeatStart (tReset - upbeatPad) raised (e 208)
  after_active {c : Tip.Ctrl} : c.Good → Active tBack 0.75 (Nominal.afterRun c) cost
  after_near {c : Tip.Ctrl} : c.Good → Near (Nominal.afterRun c) (Nominal.afterRun 0)
  trim {c : Tip.Ctrl} : c.Good →
    ∀ t, Nominal.afterRun c t ≠ Nominal.afterRun 0 t → t ∈ Set.Ioo 0.37 Slot.flip
  fade_regular : Regular Nominal.fade
  fade (t) : JetBound (Metric.closedBall 0 (e 210)⁻¹) Nominal.fade t 1
  fade_range (t) : Nominal.fade t ∈ Set.Icc 0 1
  fade_early {t} : t ≤ Nominal.launch → Nominal.fade t = 0
  morning {t} : upbeatStart ≤ t → Nominal.fade t = 1
  shore : Nominal.shore.Good

section
variable [Proper]

namespace Proper

omit [Proper] in
private theorem opens : Nominal.launch < upbeatStart := lt_add_of_pos_right _ upbeatPad_pos

omit [Capacity] [Nominal] [Proper] in
private theorem closes : tReset - upbeatPad < tReset := sub_lt_self _ upbeatPad_pos

theorem launch_bounds : Nominal.launch ∈ Set.Ioo 0.29 tReset :=
  ⟨birth, opens.trans (rest.trans closes)⟩

theorem launch : Nominal.launch ∈ Set.Ioo tTurn tReset :=
  ⟨lt_trans (by norm_num [tTurn]) launch_bounds.1, launch_bounds.2⟩

theorem launch_pos : 0 < Nominal.launch :=
  (watch.load_pos.trans watch.load_turn).trans launch.1

theorem day {t} (ht : tReset ≤ t) : Nominal.fade t = 1 :=
  morning (rest.le.trans (closes.le.trans ht))

theorem fade_late {t} (ht : tBack ≤ t) : Nominal.fade t = 1 :=
  day (watch.reset_back.le.trans ht)

theorem upbeat : Active Nominal.launch tReset raised (e 208) :=
  pulse.widen opens.le closes.le

theorem active : Active tTurn tReset Nominal.main (e 210) :=
  main.widen (launch.1.le.trans opens.le) closes.le

end Proper

theorem launch_lt_one : Nominal.launch < 1 :=
  Proper.launch.2.trans (watch.reset_back.trans watch.back_one)

end

variable [Commission]

/-- Allowed commission: using our operational rule interface, and
accurately delivering the main velocity. -/
class Ready : Prop where
  adm : Operational Commission.rule Nominal.shore
  suppress : Suppresses Commission.rule Nominal.main Nominal.launch

/-- Prescribed program as a function of controls. These include:
side field, actuator derived from return geometry, and packing trims. -/
def score (b : Wind) (a : Anchor) (c : Tip.Ctrl) : Wave degree :=
  Commission.rule.respond b a + Nominal.afterRun c

end Transfer
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
