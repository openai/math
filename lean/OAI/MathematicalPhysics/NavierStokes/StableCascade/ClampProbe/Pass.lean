module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Round
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Sign
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Feedback
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ClampProbe.Kick
import OAI.Analysis.AsymptoticField.Entropy.Basic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ClampProbe

open Analysis.AsymptoticField RegularStages Budget
open scoped FastCol DelayedFeedback.FastGL

@[expose] public section

/-! ## Installed configuration -/

wvariable Width

class Mount where
  installed : Fixture

export Mount (installed)

wvariable Mount Running Width.Poly

/-- Installed observation estimate (eq:GC.installed, here
on arbitrary unit whole-axis inputs). -/
def SensorCheck (p : Fixture) : Prop :=
  ∀ v : ℤ → space.V, (∀ i, ‖v i‖ ≤ 1) →
    ‖(DelayedFeedback.readout p.plant p.mic (p.plant.resp v 1)).2‖ ≤
      Real.exp (-vp 936 - 20 * Expo.visc) →
    ‖(DelayedFeedback.readout p.plant p.mic (p.plant.resp v 0)).1‖ ≤ Real.exp (-glp.η)

/-- Station in installed configuration, with stabilizing law. -/
class Mounted : Prop where
  station : Stationary installed
  platform : Platform installed
  observes : SensorCheck installed
  stable : ∃ L, DelayedFeedback.Allowed glp L ∧
    DelayedFeedback.Works glp installed.plant installed.mic (DelayedFeedback.CausalAutonomousOperators.ofWindow L) ∧
    ControllerOperation.Programmed (installed.tape 0) L
  null : (installed.tape 0).y.val = 0
  knobs : installed.mode.knobs = none
  override : installed.mode.override = none

end

/-!
## Stocking the Minus shelf

GC/GT. A way to obtain temporal smoothness (membership in a closed
submodule) even after stationary correction. Given one-play invariance,
iterate the nonlinear clamped supply at the station; comparison
in its own GL weights against the station there contracts, so we
have invariant approximations getting arbitrarily close.

Then pass invariance to tangents by secants and use GL.
-/

section
open Filter Topology

/-! ### Invariance up to the station -/

private theorem closed_limit {X : Type*} [MetricSpace X] {R : Set X} (hc : IsClosed R)
    (P : ℝ → X → Prop) {x : X} {t a b : ℝ} (ha : 0 < a)
    (bound : ∀ s y, P s y → dist y x ≤ Real.exp (s + b))
    (init : ∃ y ∈ R, P t y)
    (step : ∀ s ≤ t, ∀ y ∈ R, P s y → ∃ z ∈ R, P (s - a) z) :
    x ∈ R := by
  have iter (n : ℕ) : ∃ y ∈ R, P (t - n * a) y := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero]
    | succ n ih =>
      obtain ⟨y, hy, p⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact step _ (sub_le_self _ (by positivity)) y hy p
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((t + b - Real.log ε) / a)
  obtain ⟨y, hy, p⟩ := iter n
  refine ⟨y, hy, ?_⟩
  rw [dist_comm, ← Real.exp_log hε]
  exact (bound _ y p).trans_lt (Real.exp_lt_exp.mpr (by
    linarith only [(div_lt_iff₀ ha).mp hn]))

private theorem secant [Scale] {A B : VS} {f : A ⇝ B} {x v : A.X}
    {R : Submodule 𝓡 B.X} (hc : IsClosed (R : Set B.X)) {L : ℝ} (hf : f.Reg L)
    (hx : f.Ok x) (h : ∀ᶠ t : 𝓡 in 𝓝 0, f.out (x + t • v) ∈ R) :
    f.out x ∈ R ∧ f.d x v ∈ R := by
  have h0 : f.out x ∈ R := by simpa using h.self_of_nhds
  refine ⟨h0, hc.mem_of_tendsto
    (((hf.hasFDerivAt hx).hasLineDerivAt v).tendsto_slope_zero) ?_⟩
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht =>
    R.smul_mem _ (R.sub_mem ht h0)

section
wvariable PanelLaw Width.Poly HarmonicTransfer.FarApart

variable {R : Submodule 𝓡 Rack.X}
  {p : Fixture}
  (h : StableRack R)
  (station : Stationary p)
  (c : DelayedFeedback.Clamp glp p.plant)

include h station c

/-- Approach the actual stationary ports from within the module. -/
private theorem station_member : p.panel.2.2 ∈ R := by
  let x := p.panel.2.2
  refine closed_limit h.closed (t := -0.3 * vp 936) (fun s y => c.w.mem s (y - x))
    (b := glp.B) glp.a_pos ?_ ?_ ?_
  · intro s y hy
    rw [dist_eq_norm]
    exact c.outer hy
  · refine ⟨_, h.packet x.2.2, c.inner ?_⟩
    rw [norm_sub_rev]
    change max ‖x.1 - 0‖ (max ‖x.2.1 - 0‖ ‖x.2.2 - x.2.2‖) ≤ _
    rw [sub_zero, sub_zero, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    exact station.small.trans (by trop [])
  -- Given an approximation with displacement charged at s, charge
  -- the next via the contraction (plus small nonlinear error).
  intro s hs y hy hyx
  let q : Fixture := ⟨p.mode, p.panel + injectRow (0, y - x)⟩
  have sub : q.panel - p.panel = injectRow (0, y - x) := add_sub_cancel_left ..
  have d : ‖q.panel - p.panel‖ ≤ Real.exp (s + glp.B) := by
    rw [sub, norm_injectRow]
    exact max_le (norm_zero.trans_le (Real.exp_pos _).le) (c.outer hyx)
  have fee := d.trans (show _ ≤ panelFee⁻¹ by trop [lin% hs])
  have reg := PanelLaw.regulated p.mode
  have g : q.Good := reg.safe station.good fee
  have mem : q.panel.2.2 ∈ R := by
    change x + (y - x) ∈ R
    rwa [add_sub_cancel]
  refine ⟨_, (h.play q g mem).1, ?_⟩
  rw [← sub_add_cancel ((supply q.mode).out q.panel - x) (p.plant.dyn (0, y - x))]
  refine c.add (c.inner ?_) (c.contract (norm_zero.trans_le (Real.exp_pos _).le) hyx)
  have e := reg.taylor_d station.good fee
  conv at e => lhs; rw [sub, station.tie]
  exact e.trans (by trop [lin% hs, d])

/-! ### Invariance along tangent directions -/

wvariable Running ExchangeMoments.ShelfLaw

/-- Pass module stability to the supply derivative (by secants).
The same reasoning handles shelf storage on the Minus tap. -/
private theorem direction (r : RowVS.X) (hr : r.2 ∈ R) :
    p.plant.dyn r ∈ R ∧
    (ControllerOperation.minusView (p.tape r)).val ∈ ExchangeMoments.Shelf.minus ∧
    (ControllerOperation.minusView (p.tape r)).vel ∈ ExchangeMoments.Shelf.minus := by
  have tap : Offered p.mode ExchangeMoments.PVM ControllerOperation.minusView :=
    ControllerOperation.minus_offer
  let G := panelTap p.mode ExchangeMoments.PVM ControllerOperation.minusView
  have reg := PanelLaw.regulated p.mode

  let trial (t : 𝓡) : RegularStages.Panel.X := p.panel + t • injectRow r
  have seg : ∀ᶠ t in 𝓝 0, (supply p.mode).out (trial t) ∈ R ∧
      G.out (trial t) ∈ ExchangeMoments.Shelf.minus := by
    have cont : Continuous trial := by unfold trial; fun_prop
    filter_upwards [cont.continuousAt.eventually (reg.isOpen.mem_nhds
      (by simp [trial]; exact station.good))] with t ht
    let q : Fixture := ⟨p.mode, trial t⟩
    have g : q.Good := ht
    have e : G.out (trial t) = (ControllerOperation.minusView (q.tape 0)).val :=
      (g.hit tap (injectRow 0)).val
    rw [e]
    exact h.play q g
      (R.add_mem (station_member h station c) (R.smul_mem t hr))

  have tapreg := PanelLaw.tap tap
  refine ⟨(secant h.closed reg station.good (seg.mono fun _ => And.left)).2, ?_⟩
  rw [Fixture.tape, ← (station.good.hit tap _).run]
  change G.out p.panel ∈ ExchangeMoments.Shelf.minus ∧
    G.push p.panel (injectRow r) ∈ ExchangeMoments.Shelf.minus
  rw [tapreg.push station.good]
  exact secant ExchangeMoments.ShelfLaw.minus_closed tapreg station.good
    (seg.mono fun _ => And.right)

/-- Apply GL invariance with the submodule to keep all solved probes on the shelf. -/
private theorem stored (a : Shot space) :
    (ControllerOperation.minusView (p.frame a)).val ∈ ExchangeMoments.Shelf.minus ∧
    (ControllerOperation.minusView (p.frame a)).vel ∈ ExchangeMoments.Shelf.minus := by
  refine (direction h station c _ ?_).2
  exact a.invariant c h.closed R.zero_mem fun v z v' z' _ hz _ hz' =>
    h.splice (direction h station c (v, z) hz).1 (direction h station c (v', z') hz').1

end

/-- Temporal smoothness yields storage on all issued shot frames. -/
public theorem stock :
    WStep (Running PanelLaw VisibleLaw Backdrop ExchangeMoments.ShelfLaw) (: VisibleShelf) := by
  filter_upwards
  intros
  obtain ⟨_, h⟩ := Backdrop.has
  have both := stored h VisibleLaw.station VisibleLaw.platform.opened.clamp.some
  exact ⟨fun a => (both a).1, fun a => (both a).2⟩

end

/-! ## Observation at the tuner ticket -/

section
wvariable Running Width.Poly

private theorem x_shot {p : Fixture} (hp : Platform p) (a : Shot space) :
    (p.frame a).x.vel = (show Tests.X from (a.v a.i).1) - Tests.embed (pull (p.strike a).2) := by
  rw [Film.x, Fixture.frame, hp.good.head]
  rfl

wvariable RefCert SignedShots VisibleLaw Tests.Meter

/-- At a shot giving reference rank loss, the clamp output is small
at the visible station. Use RefCert on the positive reference; the live
agreements; and the vertical comparison (read at actual x). -/
private theorem visible_bound (a : Shot space)
    (hr : ca.RawRank reference.K (reference.dotK (refZip a))) :
    ‖Tests.embed (pull (visible.strike a).2)‖ ≤ Real.exp (-glp.η) := by
  have signed_bound : ‖Tests.embed (pull (chosenRef.strike a).2)‖ ≤ Real.exp (-glp.η) := by
    have plus := RefCert.det a hr
    have pp : Platform plusRef := SignedShots.platform _
    rw [(pp.sweep a).k, Ball.extract_k,
      (SignedShots.live (flat true) chosenSign a).k] at plus
    exact plus
  have nx : ‖(visible.frame a).x.vel - (chosenRef.frame a).x.vel‖ ≤ Real.exp (-0.3 * vp 936) :=
    (norm_snd_le _).trans (VisibleLaw.near a (Running.head visible.mode).r.l.l)
  rw [x_shot VisibleLaw.platform, x_shot (SignedShots.platform _),
    sub_sub_sub_cancel_left, norm_sub_rev] at nx
  exact um_pass (nx.trans (by trop [])) signed_bound

wvariable Won Comparison

/-- Retune from CA. Get actual base reading zero.
Small tangent reading ⇒ small trial reading ⇒ rank loss on reference
tests ⇒ small clamp response at Visible. -/
private theorem tune :
    ∃ w : ControllerOperation.Ticket,
      w.ink = Visible.ticket.ink ∧ w.trim = Visible.ticket.trim ∧
      (w.listen (visible.tape 0)).y.val = 0 ∧
      ∀ a : Shot space,
        ‖(w.listen (visible.frame a.next)).y.vel‖ ≤ ca.threshold →
        ‖Tests.embed (pull (visible.strike a).2)‖ ≤ Real.exp (-glp.η) := by
  obtain ⟨trial, cert, compared⟩ := Comparison.trial
  have c := VisibleLaw.platform.opened.clamp.some
  obtain ⟨u, h0, rank⟩ := Won.answered trial trialSet cert.regular (fitsBits_ca.low_pairs c c)
  obtain ⟨w, ink, trim, base, sound⟩ := cert.retune u
  refine ⟨w, ink, trim, base.trans h0, fun a h => visible_bound a ?_⟩
  rw [sound a] at h
  exact rank _ (a.zip_mem ..) _ (a.zip_mem ..) (compared a) h

end

section
wvariable Running Width.Poly ControllerOperation.Seeds Target

/-- Ready to call LatePlay and stabilize. -/
private structure Cleared (p : Fixture) : Prop where
  station : Stationary p
  platform : Platform p
  literal : p.mode.override = none
  meter : ‖(p.tape 0).meter.val - Target.meter‖ ≤ Real.exp (-0.3 * vp 936)
  observation : SensorCheck p
  null : (p.tape 0).y.val = 0
  shelf (a : Shot space) : (ControllerOperation.minusView (p.frame a)).val ∈
    ExchangeMoments.Shelf.minus ∧
    (ControllerOperation.minusView (p.frame a)).vel ∈ ExchangeMoments.Shelf.minus
  seed : p.mode.late = ControllerOperation.Seeds.late
  knobs : ∃ w : ControllerOperation.Ticket, p.mode.knobs = some w.select

wvariable RefCert SignedShots VisibleLaw VisibleShelf Tests.Meter Won Comparison
  PanelLaw ProbeLaw PaletteLaw ControllerOperation.Moves Plateau EpochKeys

/-- Retune and draw the observation conclusion with station and
placement still intact (the retained meter inequality comes from
vertical proximity). -/
private theorem cleared : ∃ p, Cleared p := by
  obtain ⟨w, ink, trim, null, via⟩ := tune
  let p : Fixture := ⟨w.set visible.mode, visible.panel⟩
  have station := VisibleLaw.station
  have knobs : visible.mode.knobs = some Visible.ticket.select := by
    rw [VisibleLaw.mode]
    rfl
  have valid (r) : Valid p.mode (w.listen (visible.tape r)) :=
    ControllerOperation.Moves.listen (station.good.valid r) knobs ink trim
  obtain ⟨good, tape, frame, plant, out⟩ :=
    retape (q := p) station.good w.listen rfl (fun _ => rfl) (fun _ => rfl) valid
  have s : Stationary p :=
    ⟨good, station.switch, station.levers, station.pulled, out.trans station.tie, station.small⟩
  have painted := PaletteLaw.painted chosenSign
  exact ⟨p, {
    station := s
    platform := platform_of_ready good s.packetTie (by rw [plant]; exact VisibleLaw.platform.ready)
    literal := by
      change visible.mode.override = _
      rw [VisibleLaw.mode]
      exact (Plateau.header (painted.good.valid 0) (by
        rw [painted.good.head]
        exact painted.green)).literal
    meter := by
      let a : Shot space := ⟨0, by simp, 0⟩
      have tap := (Running.offers visible.mode).meter
      have h := (norm_fst_le _).trans (VisibleLaw.near a tap)
      change ‖(visible.tape _).meter.val - (chosenRef.tape _).meter.val‖ ≤ _ at h
      rw [painted.meter, station.good.val_tape tap _ 0] at h
      rw [tape]
      exact h
    observation := by
      intro v hv h
      let a : Shot space := ⟨v, hv, 0⟩
      have y : DelayedFeedback.tap p.mic (p.plant.resp v 1) = (p.frame a.next).y.vel :=
        ProbeLaw.tap_mic good (p.strike a.next)
      rw [DelayedFeedback.readout_apply, y, frame] at h
      rw [plant, DelayedFeedback.readout_apply]
      exact via a h
    null := by rw [tape, null]
    shelf := fun a => by rw [frame]; exact ⟨VisibleShelf.val a, VisibleShelf.vel a⟩
    seed := by
      change visible.mode.late = _
      rw [VisibleLaw.mode]
      exact painted.late.trans EpochKeys.late
    knobs := ⟨w, rfl⟩
  }⟩

end

/-! ## Installation -/

/-! ### Issuing tests -/

open Replay

section

wvariable Running Width.Poly ControllerOperation.Seeds Target

namespace Cleared

variable {p : Fixture} (h : Cleared p)
include h

omit [Running] in
private theorem zero : (0, 0) ∈ collection p.plant :=
  zero_mem_collection h.platform.opened.clamp.some

wvariable PanelLaw Width.Sized HarmonicTransfer.FarApart

private theorem spool : ControllerOperation.Spool p.mode (collection p.plant)
    (fun i => p.tape i.1) (fun i => p.tape i.2) := by
  have g := h.station.good
  have ni : NearlyInternal (fun r => (p.tape r).head) := by
    simp only [g.head]
    exact (NearlyInternalOn.const _).prod (PanelLaw.ni.after ni_injectRow)
  refine ⟨?_, ⟨fun _ => g.valid _, ni.after NearlyInternalOn.id.fst, ?_⟩,
    ⟨fun _ => g.valid _, ni.after NearlyInternalOn.id.snd, ?_⟩, ?_⟩
  · exact (few_collection h.platform.opened.clamp.some fitsBits_ca).mono ca_d_le
  all_goals
    intro i hi
    obtain ⟨a, rfl⟩ := collection_sub _ hi
  · exact h.shelf a
  · exact h.shelf a.next
  · exact (h.platform.link a).symm

end Cleared

end

/-! ### A worked horizontal step -/

section
wvariable Running Width.Poly

private def place (p : Fixture) (s : CapsuleExposure.Setting .late) (b : BPort.X) : Fixture where
  mode := { p.mode with late := s, knobs := none }
  panel := (p.panel.1, p.panel.2.1, swap (S := space) p.panel.2.2 b)

/-- What we gain from one replayed row after making packet changes
on input (giving the new row `r'`) and on output (packet becomes `b`).
Includes base conclusions since needed for the replay on zero. -/
private structure Gain (p q : Fixture) (L : ControllerOperation.MemoryLaw) (r r' : RowVS.X)
    (b : BPort.X) : Prop where
  dyn : q.plant.dyn r' = swap (S := space) (p.plant.dyn r) b
  read : DelayedFeedback.readout q.plant q.mic r'.2 = DelayedFeedback.readout p.plant p.mic r.2
  station : Stationary q
  mic : (q.tape r').y.val = (p.tape r).y.val
  meter : (q.tape r').meter.val = (p.tape r).meter.val
  programmed : ControllerOperation.Programmed (q.tape r') L

wvariable ControllerOperation.LatePlay Target PanelLaw ProbeLaw Width.Sized HarmonicTransfer.FarApart

/-- Installing on the tests: use late replay to gain the matches
at every right-hand play in these couples. -/
private theorem install {p : Fixture} (h : Cleared p) (L : ControllerOperation.MemoryLaw)
    (ok : DelayedFeedback.Allowed glp L) :
    ∃ s b, ∃ (update : RowVS.X →L[𝓡] BPort.X),
      ∀ l r, (l, r) ∈ collection p.plant →
        Gain p (place p s b) L r (r.1, swap (S := space) r.2 (update l)) (update r) := by
  obtain ⟨w, knob⟩ := h.knobs
  have S := h.station
  have g := S.good
  obtain ⟨s, b, upd, run⟩ := ControllerOperation.LatePlay.replay (x := p.head) L
    h.spool ⟨_, h.zero⟩
    (fun _ _ => ⟨congrArg Dot.val (g.head _), congrArg Dot.val (g.head _)⟩)
    h.seed knob ok
  let update := upd ∘L chart ∘L injectRow
  refine ⟨s, b, update, ?_⟩
  intro l r hm
  specialize run (l, r) hm
  dsimp only at run
  obtain ⟨f, valid, head, vel, give, out, echo, meter, prog⟩ := run
  let q := place p s b
  let t : RowVS.X := (r.1, swap (S := space) r.2 (update l))

  -- The replayed transcript is precisely the new tape on t.
  rw [g.head] at head out
  rw [g.head r, g.head l] at vel
  have hh : f.head = (q.head, chart (injectRow t)) := Prod.ext head vel
  obtain ⟨good, tape⟩ := taped (q := q) valid t hh

  -- Matching on supplies, readings and placement.
  subst f
  have tie : (supply q.mode).out q.panel = q.panel.2.2 := by
    rw [good.tape_out t, give]
    change swap (S := space) (splitPorts (p.tape r).give.val) b = _
    rw [← g.tape_out, S.tie]
    rfl
  have station : Stationary q := ⟨good, S.switch, S.levers, S.pulled, tie, S.small⟩
  change Gain p q L r t _
  refine ⟨?_, ?_, station, congrArg Dot.val echo, meter, prog⟩
  · rw [good.dyn, g.dyn, out]
    rfl
  · rw [DelayedFeedback.readout_apply, DelayedFeedback.readout_apply,
      ProbeLaw.tap_mic good t, ProbeLaw.tap_mic g r, echo]
    rfl

end

/-! ### Closing the comparison square -/

section
wvariable Running PanelLaw ProbeLaw AssayBounds.Resilient Plateau HarmonicTransfer.FarApart

/-- Return with installed settings to zero visibility (the shadow `q`).
Recover Green there from smallness, stationarity and meter placement.
Thus even installed settings have an independent vertical comparison.
-/
private theorem via_shadow {p : Fixture} (h : Stationary p)
    (literal : p.mode.override = none)
    (meter : ‖(p.tape 0).meter.val - Target.meter‖ ≤ Real.exp (-0.3 * vp 936)) :
    Platform p := by
  let q := DeletionComparison.still p.mode p.panel.2.2.2.2
  have d : ‖p.panel - q.panel‖ ≤ Real.exp (-0.5 * vp 936) := by
    change max ‖_ - 0‖ (max ‖_ - 0‖ (max ‖_ - 0‖ (max ‖_ - 0‖ ‖_ - p.panel.2.2.2.2‖))) ≤ _
    rw [h.switch, h.levers, sub_zero, sub_zero, sub_zero, sub_zero, sub_self, norm_zero, norm_zero]
    rw [max_eq_left (norm_nonneg p.panel.2.2.2.1)]
    exact max_le switch_small (max_le (Real.exp_pos _).le h.small)
  have near : ‖q.panel - p.panel‖ ≤ panelFee⁻¹ := (um_symm d).trans (by trop [])
  have err : panelFee * ‖q.panel - p.panel‖ ≤ Real.exp (-0.1 * vp 936) :=
    (mul_le_mul_of_nonneg_left (um_symm d) (Real.exp_pos _).le).trans (by trop [])

  have reg := PanelLaw.regulated p.mode
  have g : q.Good := reg.safe h.good near
  have green : Green q.mode q.head := by
    apply DeletionComparison.enter (g.valid 0) (congrArg Dot.val (g.head 0)) literal
    · have tap := (Running.offers p.mode).meter
      refine um_trans ?_ (meter.trans (by trop []))
      unfold Fixture.tape
      rw [← (g.hit tap (injectRow 0)).val, ← (h.good.hit tap (injectRow 0)).val]
      exact ((PanelLaw.tap tap).lip h.good near).trans err
    · refine um_trans ((reg.lip h.good near).trans err) ?_
      rw [h.tie]
      exact ((norm_snd_le _).trans (norm_snd_le (p.panel - q.panel))).trans
        (d.trans (by trop []))

  exact platform_of_ready h.good h.packetTie
    (AssayBounds.Resilient.near g green h.good (dyn_close g rfl d))

end

section
wvariable Width.Poly Running

omit [Running] in
private theorem SensorCheck.transfer {p q : Fixture} (h : SensorCheck p)
    (a : Platform p) (b : Platform q)
    (s : DelayedFeedback.Same p.plant p.mic q.plant q.mic) :
    SensorCheck q := by
  obtain ⟨hx, hy⟩ := s.eq a.opened b.opened
  intro v hv
  have bd : DelayedFeedback.SeqBd v := ⟨_, hv⟩
  have eq (i) : DelayedFeedback.readout p.plant p.mic (p.plant.resp v i) =
      DelayedFeedback.readout q.plant q.mic (q.plant.resp v i) := by
    rw [a.opened.clamp.some.readout_resp _ bd,
      b.opened.clamp.some.readout_resp _ bd, hx, hy]
  rw [← eq, ← eq]
  exact h v hv

end

/-- Use the challenge on visible shots; synthesize and install the law. -/
public theorem mount :
    WStep (Running PanelLaw ProbeLaw AssayBounds.Resilient Tests.Meter PaletteLaw SignedShots
      VisibleLaw VisibleShelf Won Comparison RefCert
      Plateau EpochKeys ControllerOperation.Moves ControllerOperation.LatePlay)
      (Mount : Mounted) := by
  filter_upwards
  intros
  obtain ⟨p, h⟩ := cleared
  obtain ⟨L, ok, stable⟩ := h.platform.opened.synthesize_reduced fun v hv _ small =>
    h.observation v hv (small.trans threshold_le_ca)
  obtain ⟨s, b, update, run⟩ := install h L ok
  let q := place p s b
  -- The (0,0) test gives the needed station, program and placement.
  have base : Gain p q L 0 0 0 := by
    have z := run 0 0 h.zero
    rw [map_zero] at z
    exact z
  have pq := via_shadow base.station h.literal (by rw [base.meter]; exact h.meter)
  -- Horizontal transfer on impulses, now that we have clamps on both sides.
  have same := same_of_update h.platform.opened pq.opened update fun l r hr =>
    ⟨(run l r hr).dyn, (run l r hr).read⟩
  let m : Mount := ⟨q⟩
  exact ⟨m, base.station, pq, h.observation.transfer h.platform pq same,
    ⟨L, ok, stable.transfer h.platform.opened pq.opened same, base.programmed⟩,
    base.mic.trans h.null, rfl, h.literal⟩

end StableCascade.ClampProbe

end

end OAI.MathematicalPhysics.NavierStokes
