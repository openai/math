module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ClampProbe.Frame
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Profile
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Sign
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Thread
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages

open Analysis.AsymptoticField Budget ClampProbe
open scoped FastCol DelayedFeedback.FastGL

/-! ### Stations, proximity -/

section

wvariable Running

/-- Solved station, already using static power instead of exogenous control,
and with fields still small on absolute scales. -/
structure Stationary (p : Fixture) : Prop where
  good : p.Good
  switch : p.panel.1 = (cpowN (-vp 936), ControllerOperation.fullStatic)
  levers : p.panel.2.1 = 0
  pulled : pull p.panel.2.2 = 0
  tie : (supply p.mode).out p.panel = p.panel.2.2
  small : max ‖p.panel.2.2.1‖ ‖p.panel.2.2.2.1‖ ≤ Real.exp (-0.5 * vp 936)

/-- Base packet makes it from give to receive at this fixture. -/
def PacketTie (p : Fixture) : Prop :=
  ((supply p.mode).out p.panel).2.2 = p.panel.2.2.2.2

theorem PacketTie.tape {p : Fixture} (h : PacketTie p) (hp : p.Good) (l r) :
    (p.tape l).give.val.2.2 = (p.tape r).packet.val := by
  rw [Film.packet, Film.port, hp.head]
  rw [PacketTie, hp.tape_out l] at h
  exact h

namespace Stationary

variable {p : Fixture} (h : Stationary p)
include h

omit [Running] in
theorem head :
    p.head = ((cpowN (-vp 936), ControllerOperation.fullStatic), 0, gatherPorts p.panel.2.2) := by
  rw [Fixture.head, chart_apply, h.switch, h.levers, h.pulled, map_zero, sub_zero]
  rfl

omit [Running] in
theorem packetTie : PacketTie p :=
  congrArg (fun x : Rack.X => x.2.2) h.tie

theorem vis (r) : (p.tape r).vis.val = cpowN (-vp 936) := by
  change (p.tape r).head.val.1.1 = _
  rw [h.good.head, h.head]

theorem power (r) : (p.tape r).power.val = ControllerOperation.fullStatic := by
  change (p.tape r).head.val.1.2 = _
  rw [h.good.head, h.head]

theorem u (r) : (p.tape r).u.val = 0 := by
  change (p.tape r).head.val.2.1.2 = _
  rw [h.good.head, h.head]
  rfl

end Stationary

/-- Two films close on every exposed tap. The comparison need not assume
both are plays at `m`; the argument `m` only tells us which taps are covered. -/
def Glimpse (m : Mode) (f g : Film) : Prop :=
  ∀ {A : VS} {t}, Offered m A t → ‖t f - t g‖ ≤ Real.exp (-0.3 * vp 936)

end

/-! ### Sharp probes on a fixture -/

section
wvariable Width.Poly Running

/-- One probe shot, yielding the row in panel directions.
Same as `s.spur p.plant`, here typed for the Ball sweep API. -/
def Fixture.strike (p : Fixture) (s : Shot space) : Ball.Case BPort := s.spur p.plant

/-- The play from a probe shot. -/
def Fixture.frame (p : Fixture) (s : Shot space) : Film := p.tape (p.strike s)

/-- Solved test API at a slot (not necessarily at a station). -/
structure Platform (p : Fixture) : Prop where
  good : p.Good
  ready : Ball.Ready AssayBounds.purse p.plant
  opened : DelayedFeedback.Open glp p.plant p.mic
  link (s) : (p.frame s.next).packet = (p.frame s).issue.l

theorem Fixture.Good.frame_valid {p : Fixture} (hp : p.Good) (s) :
    Valid p.mode (p.frame s) := hp.valid _

omit [Width.Poly] in
theorem Fixture.Good.val_tape {p : Fixture} (hp : p.Good) {A : VS} {t}
    (ht : Offered p.mode A t) (r r') :
    (t (p.tape r)).val = (t (p.tape r')).val := by
  refine ht.val_eq (hp.valid r) (hp.valid r') ?_
  change (p.tape r).head.val = (p.tape r').head.val
  rw [hp.head, hp.head]

omit [Width.Poly] in
theorem Fixture.Good.ni_tape [PanelLaw] {p : Fixture} (hp : p.Good)
    {A : VS} {t} (ht : Offered p.mode A t) :
    NearlyInternal fun r => t (p.tape r) := by
  have h := (PanelLaw.tap ht).ni_run.comp
    ((NearlyInternalOn.const p.panel).prod ni_injectRow) (fun _ _ => hp)
  exact h.congr fun r _ => (hp.hit ht (injectRow r)).2.symm

namespace Platform

variable {p : Fixture} (hp : Platform p)
include hp

omit [Running] in
theorem norm (a : Shot space) : ‖p.strike a‖ ≤ fee 931 :=
  a.spur_norm hp.opened.clamp.some

omit [Running] in
theorem mega (a : Shot space) : Ball.Mega AssayBounds.purse (p.strike a) := by
  obtain ⟨c, h⟩ := hp.ready.clamp
  exact h _ (a.unit _) (a.ball c)

theorem valid (s) : Valid p.mode (p.frame s) :=
  hp.good.frame_valid s

theorem sweep [Tests.Weight] [Tests.Meter] (s) : AssayBounds.Sweep (p.strike s) (p.frame s) :=
  hp.good.case _

end Platform

wvariable PanelLaw ProbeLaw

/-- Ball clamp availability drives the test platform.
We'll use this at Green signed fixtures and again at stations by
robustness from nearby Green fixtures. -/
theorem platform_of_ready {p : Fixture}
    (hp : p.Good)
    (packet : PacketTie p)
    (ready : Ball.Ready AssayBounds.purse p.plant) : Platform p := by
  refine ⟨hp, ready, ready.opened p.mic (ProbeLaw.sense hp), fun a => ?_⟩
  obtain ⟨c, _⟩ := ready.clamp
  change (p.tape (p.strike a.next)).packet = (p.tape (p.strike a)).issue.l
  apply Prod.ext
  · exact (packet.tape hp _ _).symm
  · rw [Film.packet, Film.port, hp.head]
    have h := (a.adj c).b
    rw [hp.dyn] at h
    exact h

end

/-! ### Fitting the probes and reading thresholds -/

section
open HarmonicTransfer

variable [Scale] [p : Params] [Width] [Width.Poly] [Width.Sized] [FarApart]

theorem threshold_le_ca : Real.exp (-Budget.glp.D) ≤ ca.threshold := by
  apply Real.exp_le_exp.mpr
  change -(Budget.vp 931 + Budget.vp 938.5) ≤ -Budget.vp 936 - 20 * Expo.visc
  separate

theorem ca_d_le : ca.d ≤ ControllerOperation.testBill := by
  change 0.001 * (Expo.visc * p.S 981) ≤ _
  separate

theorem fitsBits_ca : ClampProbe.FitsBits space ca.d := by
  have hu : (fun i => ((Width.table i).u : ℝ)) ≼ scalePower ca.d := by
    refine Growth.trans (R := scalePower (p.S 204)) ?_ (growth_scalePower ?_)
    · exact Growth.of_le_scalePower (Width.Sized.pins.mono fun _ h =>
        le_of_eq ((Real.norm_of_nonneg (Nat.cast_nonneg _)).trans h.u))
    · change _ ≤ 0.001 * (Expo.visc * p.S 981)
      separate
  exact ⟨ca.d_nonneg, hu, hu⟩

end

end StableCascade.RegularStages

namespace StableCascade.ClampProbe

open Analysis.AsymptoticField RegularStages Budget
open scoped FastCol DelayedFeedback.FastGL

section

/-! ### Palette of signed fixtures; tests -/

wvariable Palette Running

/-- Probe results on each signed fixture. Agreements off the dead packet
are on *strikes* (solved trace rows), even though full plants may differ. -/
class SignedShots : Prop where
  platform s : Platform (signed s)
  live s t a : Live ((signed s).strike a).2 ((signed t).strike a).2

/-- Reference fixture, all positive. -/
abbrev plusRef : Fixture := signed (flat true)
/-- Reference fixture, all negative. -/
abbrev minusRef : Fixture := signed (flat false)

/-- Zipped test datum: the two consecutive rows on `plusRef` and on
`minusRef` from a single shot. -/
def refZip (a : Shot space) : Zip space :=
  a.zip plusRef.plant minusRef.plant

/-- Set for the reference test. Same as `Set.range refZip` by construction. -/
def refSet : Set (Zip space) := pairs plusRef.plant minusRef.plant

/-! ### Charging the challenge -/

class Reference where
  reference : ca.Ref (Zip space)

class DeletePool where
  deletePool : Set ca.Y

export Reference (reference)
export DeletePool (deletePool)

wvariable Reference DeletePool

class RefLaw : Prop where
  regular : reference.Regular refSet

class DeleteLaw : Prop where
  low : LowBits ca.d deletePool

/-- Deterministic certificate. Needn't precede choosing the signs. -/
class RefCert : Prop where
  det (a : Shot space) :
    ca.RawRank reference.K (reference.dotK (refZip a)) →
    ‖Tests.embed (Tests.extract (plusRef.frame a).k.vel)‖ ≤ Real.exp (-glp.η)

/-! ### Chosen signing; building the visible station -/

class SignChoice where
  chosenSign : ca.Sign

export SignChoice (chosenSign)
wvariable SignChoice

/-- The chosen sign wins: tuners can be chosen *after* learning the
low-entropy challenged experiment, so the base reading is zero
and every small dot reading leads to rank loss wherever the
comparison holds. -/
class Won : Prop where
  answered : reference.Wins refSet deletePool chosenSign

/-- Chosen signed reference. -/
abbrev chosenRef : Fixture := signed chosenSign

/-- Visible fixture; late ticket setting its mode. -/
class Visible where
  visible : Fixture
  ticket : ControllerOperation.Ticket

export Visible (visible)
wvariable Visible

/-- Station, sharp probe access, and vertical proximity. The comparison
is at every offered tap against the signed transcript with refreshed
`lit` field (only that field may differ). -/
class VisibleLaw : Prop where
  station : Stationary visible
  platform : Platform visible
  mode : visible.mode = Visible.ticket.set chosenRef.mode
  near (a : Shot space) :
    Glimpse visible.mode (visible.frame a) (Visible.ticket.refresh (chosenRef.frame a))

/-! ### Observing on the visible station -/

/-- Here test datum lies on the diagonal; same shot as used to compare
with a `refZip`. -/
def trialZip (a : Shot space) : Zip space :=
  a.zip visible.plant visible.plant

/-- Same as `Set.range trialZip`. -/
def trialSet : Set (Zip space) := pairs visible.plant visible.plant

/-- An accurate trial for the observation experiment at Visible.
Input a shot; take the microphone on its right-hand play.
Every tuner choice in the trial can be heard by retargeting a ticket. -/
structure TrialLaw (trial : ca.Trial (Zip space)) : Prop where
  regular : trial.Regular trialSet
  retune (u : ca.Picks) :
    ∃ w : ControllerOperation.Ticket, w.ink = Visible.ticket.ink ∧ w.trim = Visible.ticket.trim ∧
      (w.listen (visible.tape 0)).y.val = trial.read u ∧
      ∀ a : Shot space,
        (w.listen (visible.frame a.next)).y.vel = trial.dotRead u (trialZip a)

/-- Get deletion and aperture comparison on the same shots. -/
class Comparison : Prop where
  trial : ∃ trial : ca.Trial (Zip space), TrialLaw trial ∧
    ∀ a : Shot space, trial.Compared deletePool reference chosenSign (refZip a) (trialZip a)

end

/-! ### Temporal smoothness: shelf storage -/

section

wvariable Running

/-- Requirements on a silken submodule. -/
structure StableRack (R : Submodule 𝓡 Rack.X) : Prop where
  closed : IsClosed (R : Set Rack.X)
  packet (b) : ((0, 0, b) : Rack.X) ∈ R
  splice {x y : Rack.X} : x ∈ R → y ∈ R → ((x.1, y.2.1, x.2.2) : Rack.X) ∈ R
  play (p : Fixture) : p.Good → p.panel.2.2 ∈ R →
    (supply p.mode).out p.panel ∈ R ∧
      (ControllerOperation.minusView (p.tape 0)).val ∈ ExchangeMoments.Shelf.minus

class Backdrop : Prop where
  has : ∃ R, StableRack R

wvariable Visible Width.Poly

class VisibleShelf : Prop where
  val (a : Shot space) : (ControllerOperation.minusView (visible.frame a)).val ∈
    ExchangeMoments.Shelf.minus
  vel (a : Shot space) : (ControllerOperation.minusView (visible.frame a)).vel ∈
    ExchangeMoments.Shelf.minus

end

end StableCascade.ClampProbe

end

end OAI.MathematicalPhysics.NavierStokes
