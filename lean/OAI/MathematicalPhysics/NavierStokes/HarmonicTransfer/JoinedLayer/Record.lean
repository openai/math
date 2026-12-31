module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Page
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Control
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Signal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scope
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Anatomy of the joined layer

For the two-way transfer event and further uses, we have assembled a
layer (`Page`). Here:

* what time intervals the page uses;
* matching the transfer event to that layer and the dials we solved for;
* interval calculus and timing proofs (used in the assembly itself).

See also `Origins` for finding each sub-solver's piece in this layer.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.JoinedLayer

open AsymptoticField Slot BufferedCylinder HyperfiniteJoining TwoRegionControl Set
open scoped FastCol

section
variable [Scale] [Params]

/-! ## Slot timing

The page covers, in order:

* `rtStage` (winding)
* `tipStage` (packing)
* `foldStage` (folding)
* `ChamberSolution.hours` (remaining slot)

Overlaps of uniform width `Slot.tiny`. The `Tick` class is for early
in the construction; `Tock` concerns the actual page.
-/

abbrev rtStage [Signal] := stage Signal.launch tEnd
abbrev tipStage := stage tEnd Slot.flip
abbrev foldStage := stage Slot.flip ChargingGeometry.entry

/-- Well ordered for the common collar width. -/
structure Spaced (a b : 𝓡) : Prop where
  lt : a < b
  gap : tiny ≤ ‖b - a‖

/-- Order of seams and other key slot times. -/
class Tick : Prop where
  turn : Spaced 0 tTurn
  back : Spaced tTurn tBack
  rt : Spaced tBack tEnd
  tip : Spaced tEnd Slot.flip
  fold : Spaced Slot.flip ChargingGeometry.entry
  arch : Spaced ChargingGeometry.entry onset

/-- Time description of the assembled layer. -/
class Tock [Page] [Signal] : Prop where
  launch : Page.launch = Signal.launch
  past : Spaced tTurn Page.launch
  future : Spaced Page.launch tBack
  day : (rtStage ∪ tipStage) ∪ (foldStage ∪ ChamberSolution.hours) = Page.day
  interval : Icc Page.launch last ⊆ Page.day
  ord : Page.day.OrdConnected

namespace Tock
variable [Page] [Signal] [Tock]

theorem rt : rtStage ⊆ Page.day :=
  fun _ ht => day ▸ Or.inl (Or.inl ht)

theorem tip : tipStage ⊆ Page.day :=
  fun _ ht => day ▸ Or.inl (Or.inr ht)

theorem fold : foldStage ⊆ Page.day :=
  fun _ ht => day ▸ Or.inr (Or.inl ht)

theorem archive : ChamberSolution.hours ⊆ Page.day :=
  fun _ ht => day ▸ Or.inr (Or.inr ht)

end Tock

/-! ## Identifying pieces of this solution -/

/-- Where the page is sourced from a particular layer. -/
structure Shows [Page] (I : Set 𝓡) (L : Vortex) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (g : 𝓡 → 𝓡) : Prop where
  layer : EqOn Page.layer L (scope I)
  ambient : EqOn Page.v v I
  gamma : EqOn Page.gamma g I

theorem scope_agrees {I} {L M : Vortex} (h : EqOn L M (scope I)) {s} (hs : s ∈ I) :
    LocalAgreement L M s :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : 𝓡) (show 0 < tiny from Real.exp_pos _))
    (fun _ hσ => h ⟨hs, hσ⟩)

/-- Compatibility of layers, so in particular their bases, first variations,
and combined fields agree at this time. -/
theorem Shows.agrees [Page] {I L v g} (h : Shows I L v g) {s} (hs : s ∈ I) :
    LocalAgreement Page.layer L s :=
  scope_agrees h.layer hs

section

variable [Page] {I J : Set 𝓡} {L : Vortex} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {γ : 𝓡 → 𝓡}

theorem Shows.mono (h : Shows I L v γ) (s : J ⊆ I) : Shows J L v γ :=
  ⟨h.layer.mono (scope_mono s), h.ambient.mono s, h.gamma.mono s⟩

theorem Shows.flow (h : Shows I L v γ) :
    EqOn (Page.layer.current Page.v) (L.current v) I := by
  intro s hs
  unfold Vortex.current
  rw [(h.agrees hs).base, h.ambient hs]

theorem Shows.seed (h : Shows I L v γ) {s x} (hs : s ∈ I)
    (hx : Page.layer.Seed s x) : L.Seed s x :=
  hx.congr (h.agrees hs)

end

/-! ## What is recorded in the transfer event -/

section Event

open Transfer
variable [Capacity] [Page] [Nominal] [Event]

/-- The event's physical data (in the sense of slot units) come from
the assembled layer. The launch time and string schedule are as specified. -/
class Recorded : Prop where
  domain : Event.domain = Page.day
  launch : Page.launch = Nominal.launch
  gamma : Page.gamma = Nominal.gamma
  body : Event.body = Page.layer.base
  omega1 : Event.omega1 = Page.layer.omega1
  b1 : Event.b1 = Page.layer.b1
  ambient : Event.ambient = Page.v

variable [Stress]

theorem Recorded.combo [Recorded] : combo = Page.layer.combined := by
  funext s x
  rw [Transfer.combo, Recorded.body, Recorded.b1]
  rfl

/-- Through slot end with collar: formulas for the incident on a large
workspace (with clearance from child center during the singular input)
and estimates for recording the exterior (faded in at startup). -/
class Verbatim : Prop where
  main : ∀ s ∈ Page.day, s ≤ tBack →
    Page.v s = Harmonic.SolidHarmonic.VJet.ceval (Nominal.main s)
  afterBack : ∀ s ∈ Page.day, tBack ≤ s → ∀ x, Incident.zone s x →
    Page.v s x = regular s x + singField s (Event.J (psi s)) x
  reg : RegularOn (Function.uncurry source) (collar ×ˢ univ)
  exterior : ∀ s ∈ collar, ∀ x, 1 < ‖x‖ →
    JetBound (Metric.closedBall 0 ‖x‖) (source s) x (Real.exp (-10))

variable [Inner] [Responder] [Final] [Program.Script] [Commission]

/-- Relationship between the transfer event and settings of the
feedback dials: which ports, wind, actuator, trims. The program at
these dials is exactly what the rule and trims call for. The exterior
field proxy is exact. -/
class Caption : Prop where
  control : Final.control ∈ controlBox
  score (s) : Program.port Final.control s = request s
  H (s) : Event.H s = Program.port Final.control s +
    Final.pair.2.slow.ret s + Final.pair.2.fast.ret s
  J : Event.J = Final.pair.2.sing
  wind : Event.wind = Final.control.wind
  anchor : Event.anchor = Final.anchor
  trim : Event.trim = Final.control.trim
  proxy : ∀ s ∈ early, ∀ x, 1 < ‖x‖ → source s x = Final.control.proxy (s, x)

end Event

/-! ## Timing proofs -/

variable {a b c t : 𝓡}

theorem Spaced.le (h : Spaced a b) : a ≤ b := h.lt.le

theorem Spaced.mono {a' b'} (h : Spaced a b) (h₁ : a' ≤ a) (h₂ : b ≤ b') :
    Spaced a' b' :=
  ⟨h₁.trans_lt (h.lt.trans_le h₂), h.gap.trans
    (AsymptoticField.norm_mono (sub_nonneg.mpr h.le) (sub_le_sub h₂ h₁))⟩

theorem Spaced.trans (h : Spaced a b) (k : Spaced b c) : Spaced a c :=
  h.mono le_rfl k.le

section
variable [FarApart]

private theorem coarse (h : 1 / 100 ≤ b - a) : Spaced a b := by
  have p : (0 : 𝓡) < 1 / 100 := by norm_num
  refine ⟨sub_pos.mp (p.trans_le h), ChamberSolution.tiny_le.trans ?_⟩
  have k := AsymptoticField.norm_mono p.le h
  rwa [norm_div, norm_one, norm_ofNat_col, div_one] at k

private theorem coarse29 : Spaced tTurn 0.29 :=
  coarse (by norm_num [tTurn])

private theorem ticks : Tick where
  turn := coarse (by norm_num [tTurn])
  back := coarse29.mono le_rfl (le_trans (by norm_num [tReset]) watch.reset_back.le)
  rt := (coarse (by norm_num [tEnd])).mono watch.back_lt.le le_rfl
  tip := ⟨flip_gap.1, ChamberSolution.tiny_le.trans_eq flip_gap.2.symm⟩
  fold := by
    refine ⟨sub_lt_self _ (cpowN_pos _), ?_⟩
    rw [Slot.flip, sub_sub_cancel]
    trop []
  arch := (coarse (by norm_num [ChargingGeometry.entry, ChargingGeometry.calm])).mono le_rfl
    (ChamberSolution.calm_seam.trans ChamberSolution.seam_onset).le

variable [Signal] [SignalOK]

theorem past_launch : Spaced tTurn Signal.launch :=
  coarse29.mono le_rfl SignalOK.lt_launch.le

theorem future_launch : Spaced Signal.launch tBack := by
  have h : Spaced (tReset - gap) tReset := by
    refine ⟨sub_lt_self _ gap_pos, ?_⟩
    rw [sub_sub_cancel, norm_gap]
    trop []
  exact h.mono SignalOK.launch_lt.le watch.reset_back.le

end

/-! ## Intervals for assembly

Besides interval stages there are pieces running to slot end (through a
collar) and the proxy piece open-ended on the left. We need to combine
these as well, with tiny overlaps.
-/

open ChamberSolution

theorem open_early : OpenRep early :=
  Fringe.openRep_left (Real.exp_pos _) _

theorem before_mono (h : a ≤ b) : before a ⊆ before b :=
  fun _ h' => Fringe.trans_le h' h

theorem closed_early : IsClosed early :=
  (clopen_of_stable (Real.exp_pos _) (fun _ _ h k => (Fringe.ball k).trans h)).isClosed

theorem stage_after : stage a b ⊆ after a :=
  fun _ h => after_fringe.mpr (fringe_Ici (thicken_set_mono Icc_subset_Ici_self h))

theorem stage_before : stage a b ⊆ before b :=
  fun _ h => fringe_Iic (thicken_set_mono Icc_subset_Iic_self h)

theorem stage_eq (h : a ≤ b) : stage a b = after a ∩ before b := by
  ext; rw [stage, mem_thicken_Icc (Real.exp_pos _) h, mem_inter_iff, after_fringe]
  rfl

theorem Spaced.left (h : Spaced a b) (ht : t ∈ before a) : t < b :=
  Fringe.upper ht h.lt h.gap

theorem Spaced.right (h : Spaced a b) (ht : t ∈ after b) : a < t :=
  (after_fringe.mp ht).lower h.lt h.gap

theorem union_end (h : a ≤ b) (c : before b ⊆ collar) :
    stage a b ∪ (after b ∩ collar) = after a ∩ collar := by
  rw [stage_eq h]
  refine le_antisymm (union_subset (inter_subset_inter Subset.rfl c)
    (inter_subset_inter (after_mono h) Subset.rfl)) ?_
  intro t ht
  exact (le_total t b).imp (fun l => ⟨ht.1, Or.inl l⟩) (fun r => ⟨Or.inl r, ht.2⟩)

theorem inter_end (h : a ≤ b) (c : before b ⊆ collar) :
    stage a b ∩ (after b ∩ collar) = stage b b := by
  rw [stage_eq h, stage_eq le_rfl]
  exact le_antisymm (fun _ p => ⟨p.2.1, p.1.2⟩)
    (fun _ p => ⟨⟨after_mono h p.1, p.2⟩, p.1, c p.2⟩)

variable [Tick]

theorem before_entry : before ChargingGeometry.entry ⊆ collar :=
  fun _ h => le_mem_collar (Tick.arch.left h |>.trans onset_lt_last).le

theorem before_flip : before Slot.flip ⊆ collar :=
  (before_mono Tick.fold.le).trans before_entry

theorem early_lt_onset (h : t ∈ early) : t < onset :=
  (Tick.fold.trans Tick.arch).left h

variable [Signal] [SignalOK] [FarApart]

theorem rt_end : Spaced Signal.launch tEnd := future_launch.trans Tick.rt

theorem launch_flip : Spaced Signal.launch Slot.flip := rt_end.trans Tick.tip

end

theorem Steps.timing : WStep (FarApart) (: Tick) := by
  filter_upwards
  intros
  exact ticks

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
