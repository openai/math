module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.SecondTourSignalPullback
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Cadence
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 20000

open VR (bill scope flashRate)
open Tracery

/-!
## Warm snapshots

Before the actual relabels, locate positions in the pure charts.
At node F, the location stays close to identity in every direction
and can be used as input to the ticket. As in RV, at F we
stop replaying in the hot stove.
-/

namespace Locator

open NonlinearStack VV.Carriage LayerMatching MovingDomain Topology
open Leader (dirs)
variable [Scale] [p : Params]

lemma stint_pair [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] {i} (hi : i < nodeV) :
    stint i = (LaunchDepth.Track.pairBand t2) i := ite_eq_left hi

section
wvariable Stage

/-- Indicated positions at shifted phase. -/
def shots (w : Warm) : snapshots :=
  fun i β q => watch (w.player i).q (q.1, q.2, β)

wvariable Ready GridOK ReferenceMotion.Plate.OnScreen

lemma start {w : Warm} (r : w.Runs) (β) :
    EqOn (MovingDomain.freeze (shots w 0 β) t2.launch) id arena := by
  intro x hx
  rw [← GridOK.timed₂.laws.start_zero]
  have hi := Nat.zero_le nodeV
  have e := r.earned hi
  have h := (Ready.blue hi).ok
  have p : photo (t2.start 0, x, β) ∈ (troupe 0).S :=
    ⟨h.start, arena_disk hx, trivial⟩
  -- Picture starts at the pure replay; movement injective.
  exact h.move.inj _ ⟨h.start, e.in_Ω _ p⟩ ⟨h.start, arena_disk hx⟩
    ((e.position _ p).symm.trans ((e.pose β).start x (arena_disk hx)))

wvariable Handoff Issued Master.Law
omit [Ready] in
lemma spot {a : Picture} (r : a.toWarm.Runs) (u) {i} (hi : i ≤ nodeF) (β) :
    (a.carriage u).Spot i β (shots a.toWarm i β) := by
  have h := hi.trans_lt GridOK.fv
  have e := r.earned h.le
  have lift {t x} (ht : t ∈ (LaunchDepth.Track.pairBand t2) i) (hx : x ∈ arena) :
      photo (t, x, β) ∈ (troupe i).S :=
    arena_troupe ⟨(stint_pair h).symm ▸ ht, hx, trivial⟩
  exact {
    reg := e.regQ.comp (f := fun q : 𝓡 × AsymptoticVector3 => photo (q.1, q.2, β))
      (photo_regular.comp (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const β)))
        (fun _ _ => trivial))
      (fun q (h : q ∈ (LaunchDepth.Track.pairBand t2) i ×ˢ arena) => lift h.1 h.2)
    at' := fun ht hx => ⟨e.in_Ω _ (lift ht hx), e.position _ (lift ht hx)⟩
  }
end

/-! ### Gate snapshot at F -/

wvariable GridOK

def gate (x : Pt) : Pt := (t2.gate nodeF, x.2)

/-- The indicated location, frozen at F in phase coordinates. -/
def landing (w : Warm) (x : Pt) := (w.player nodeF).q (gate x)

lemma gate_mem : t2.gate nodeF ∈ stint nodeF := by
  rw [stint_pair GridOK.fv]
  have a := GridOK.timed₂.laws
  have i : nodeF < t2.m := GridOK.f.lt
  exact subset_thicken (Real.exp_pos _)
    ⟨(a.start_lt i.le).le, (a.gate_lt (Nat.lt_succ_self _) i).le⟩

wvariable Room Stage Gates LaunchDepth.Cabinet ReferenceMotion.Plate.OnScreen

abbrev patch := scope univ arena

lemma gate_in {x} (hx : x ∈ patch) : gate x ∈ (troupe nodeF).S :=
  arena_troupe ⟨gate_mem, hx.2⟩

variable {w : Warm} (r : w.Runs)
include r

lemma reg : RegularOn (landing w) patch :=
  (r.earned GridOK.fv.le).regQ.comp (f := gate) ((RegularOn.const _).prod RegularOn.id.snd)
    (fun _ => gate_in)

lemma in_disk {x} (hx : x ∈ patch) : landing w x ∈ disk :=
  (r.earned GridOK.fv.le).in_Ω _ (gate_in hx)

wvariable Ready

/-- Placement pins down location. -/
lemma pins {x y} (hx : x ∈ patch) (hy : y ∈ patch)
    (h : (w.player nodeF).Y (gate x) = (w.player nodeF).Y (gate y)) : landing w x = landing w y :=
  have hi := GridOK.fv.le
  have e := r.earned hi
  (Ready.blue hi).ok.move.inj _ ⟨gate_mem, in_disk r hx⟩ ⟨gate_mem, in_disk r hy⟩
    (((e.position _ (gate_in hx)).symm.trans h).trans (e.position _ (gate_in hy)))

lemma period {x} (hx : x ∈ patch) (i) :
    landing w (x + (0, 0, Pi.single i 1)) = landing w x := by
  refine pins r ⟨trivial, ?_, trivial⟩ hx ?_
  · simpa only [Prod.snd_add, Prod.fst_add, add_zero] using hx.2.1
  · simpa only [gate, SymbolAlgebra.ea, Prod.mk_add_mk, add_zero, Prod.snd_add] using
      ((r.earned GridOK.fv.le).playedY.loops i _ (gate_in hx))

section
wvariable Location QMandate PortMandate
lemma quiet (t) {x} (hx : x ∈ arena \ angle) (θ η) :
    landing w (t, x, θ) = landing w (t, x, η) :=
  pins r ⟨trivial, hx.1, trivial⟩ ⟨trivial, hx.1, trivial⟩
    (QuietWarm.leg r _ GridOK.fv.le _ gate_mem x hx θ η)
end

/-- Widths for the pre-relabel passive ticket, here in phase coordinates. -/
abbrev pane := dirs 0 (flashRate (R₂ nodeF))

wvariable HarmonicTransfer.FarApart Location Depth₂

/-- F is still warm. The movement justifies reading splits with negligible drift. -/
lemma drift_jet (x) (hx : x ∈ patch) :
    JetBound pane (fun y => landing w y - y.2.1) x (bill 869)⁻¹ :=
  have j := (r.earned GridOK.fv.le).displacement _ (gate_in hx)
  ((j.right (mapsTo_preimage ..)).comp_snd (fun _ h =>
    dirs_extra GridOK.fv.le ⟨norm_zero.trans_le (Real.exp_pos _).le, h.2⟩)).mono
    ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) GridOK.f.lo).trans (by tfast))

end Locator

/-!
## Position claims for registration

At F, the split horizontal frame is applied to the indicated positions:
rotation and bias based on the indicated vertical coordinate.
The snapshots drift much less even than the cost to differentiate through
the split, so we obtain the needed tiny residual through the signal rates.
Decay: in `Recorded` take as reader the camera coordinate minus the
reference.
-/

namespace Locator

variable [Scale] [p : Params]

open LayerGeneration Ticket Nominal

wvariable Seat

abbrev fieldView := WindingPlacement.window 1 ‖per‖

open VV (sight_reg sight_jet)

wvariable HarmonicTransfer.FarApart LaunchLabels.AddressOK GridOK Ready

/-- For probe decay of the drift, we read differences with fixed origin. -/
lemma reader {x} (hx : x ∈ disk) (i : Fin 2) :
    let f := fun y => (VV.sight y - VV.sight x) i
    (extra nodeF).Reader f ∧ ∀ y ∈ disk, ‖f y‖ ≤ VR.price := by
  intro f
  have m : (extra nodeF).xdirs ⊆ fieldView := by
    rw [(Ready.blue GridOK.fv.le).xdirs]
    intro v hv
    refine ⟨hv.1.trans (by tfast), hv.2.trans ?_⟩
    change (LayerMatching.Studio.ordinary (R₂ nodeF))⁻¹ ≤ _
    trop [GridOK.f.lo, Seat.per_norm]
  have j y (hy : y ∈ disk) : JetBound (extra nodeF).xdirs f y ‖w‖ :=
    ((((sight_jet hy).mono_set m).sub (JetBound.const _)).apply i).mono
      (max_le le_rfl (sight_jet hx).norm)
  exact ⟨⟨(sight_reg.sub (.const _)).apply i, _, j⟩,
    fun y hy => (j y hy).norm.trans (by rw [Seat.w_norm]; tfast)⟩

wvariable ReferenceMotion.Plate.OnScreen Nominal

/-- Offset due to locating (in split horizontal coordinates, before relabeling). -/
def drift (x : Pt) := VV.sight (landing picture.toWarm x) - VV.sight x.2.1

section
wvariable Recorded

lemma decay {x} (hx : x ∈ patch) (i) :
    VR.Decay fun z => drift (VR.cycle x z) i := by
  obtain ⟨r, b⟩ := reader (arena_disk hx.2.1) i
  have e z : gate (VR.cycle x z) = VR.cycle (gate x) z := rfl
  have d z : (VR.cycle x z).2.1 = x.2.1 := rfl
  simp only [drift, landing, e, d]
  exact Recorded.read GridOK.fv.le r b _ (gate_in hx)
end

wvariable Footage Depth₂ Location

lemma price {x} (hx : x ∈ patch) : ‖drift x‖ ≤ (bill 865)⁻¹ :=
  VV.sight_lip (arena_disk hx.2.1) (drift_jet Footage.shows.spool.toRuns _ hx).norm

/-- Label and displaced-label jets in the same field of view for reading. -/
lemma frame {x} (hx : x ∈ patch) : JetBound pane drift x ‖w‖ := by
  have b : PositiveOrderJetBound pane VR.lab x fieldView := by
    refine PositiveOrderJetBound.of_clm _
      (WindingPlacement.window_zero zero_le_one (norm_nonneg _)) ?_
    intro v hv
    refine ⟨hv.2.1.trans (by tfast), hv.2.2.1.trans ?_⟩
    unfold flashRate
    trop [GridOK.f.lo, Seat.per_norm]
  have r := Footage.shows.spool.toRuns
  have m : PositiveOrderJetBound pane (landing picture.toWarm) x fieldView := by
    refine (((drift_jet r x hx).map).add b ?_).congr ?_
    · intro u hu v hv
      have uf := (norm_hor_le u).trans hu
      have uz := (norm_le_pi_norm u 2).trans hu
      exact WindingPlacement.window_add ⟨uf.trans (by tfast),
        uz.trans (by rw [Seat.per_norm]; tfast)⟩ hv
    · exact Filter.Eventually.of_forall fun y => (sub_add_cancel _ _).symm
  exact (((sight_jet (in_disk r hx)).comp m).sub
    ((sight_jet (arena_disk hx.2.1)).comp (f := VR.lab) b)).mono (max_le le_rfl le_rfl)

wvariable Drawn QMandate PortMandate

lemma feed : Feed univ arena (flashRate (R₂ nodeF)) drift := by
  have r := Footage.shows.spool.toRuns
  refine ⟨flash_ok le_rfl, isOpen_univ.prod (Drawn.patch.isOpen.prod isOpen_univ),
    ?_, ?_, ⟨_, _, fun _ hx => frame hx⟩, ?_⟩
  · exact (sight_reg.comp (Locator.reg r) (fun _ => in_disk r)).sub
      (sight_reg.comp RegularOn.id.snd.fst (fun _ h => arena_disk h.2.1))
  · intro x hx i
    simp only [drift, period r hx, Prod.snd_add, Prod.fst_add, add_zero]
  · intro t _ x hx θ η
    rw [drift, drift, quiet r t hx θ η]

wvariable Recorded Issued LongitudeLaw Zoned Master.Law WindingPlacement.ArcOK

theorem seen (u) : (picture.carriage u).Spotted screen (shots picture.toWarm) := by
  have b (x : Pt) :
      VV.Carriage.offset (shots picture.toWarm) x.2 = drift (photo x) := rfl
  have eq : VR.still (VV.Carriage.offset (shots picture.toWarm)) = watch drift :=
    funext b
  let r := Footage.shows.spool.toRuns
  exact {
    patch := Drawn.patch
    tight := fun _ h => (Drawn.tight h).2
    spot := spot r u
    start := start r
    signal := eq.symm ▸ feed.signal
    passive := eq.symm ▸ feed.passive
    tiny := fun x hx => by
      rw [show VV.Carriage.offset _ x = _ from b (0, x)]
      exact price (photo_mem ⟨trivial, hx, trivial⟩)
    decay := by
      intro x hx i
      simp only [VR.still, b, photo_cycle]
      exact decay (photo_mem hx) i }

end Locator

/-! ## Projecting -/

open BufferedCylinder (Day Hall)
open NonlinearStack LaunchLabels ChamberPackets LayerGeneration

namespace Project

open Nominal

/-!
### Static stream

The launch field sees the shifted carrier too; here the raw feeds
are entirely scripted over the full phase domain.
-/
section
variable [Scale] [Params]

wvariable HarmonicTransfer.FarApart Scripted

def stream : Shape :=
  fun x => picture.start x.2 x.1

abbrev raw := VR.still picture.potential

lemma bound (x : XA) : ‖picture.potential x‖ ≤ VR.price :=
  (Scripted.writes.jet x).norm.trans (by tfast)

lemma decay (x) : VR.Decay fun z => raw (VR.cycle x z) := by
  obtain ⟨g, m⟩ := Scripted.writes.probe x.2 trivial
  refine ⟨g.1, fun k => ?_⟩
  change ‖pcf 1 (fun z => (vary picture.potential x.2 z : 𝓒)) k‖ ≤ _
  by_cases h : k = 0
  · subst k
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    exact norm_pcf_le one_ne_zero g.1.niOn (fun z _ => by rw [norm_algebraMap']; exact bound _) _
  rcases (show k.natAbs = 1 ∨ 1 < k.natAbs by omega) with e|e
  · rw [e, pow_one]
    exact (g.nonzero m (intCast_mem _ _) (Int.cast_ne_zero.mpr h)).trans (by tfast)
  · rw [g.high_int k e, norm_zero]
    unfold VR.price bill
    positivity

wvariable GridOK Location

lemma feed : Feed univ univ (bill 875) raw where
  vertical := ⟨Real.exp_pos _, le_rfl⟩
  op := isOpen_univ.prod (isOpen_univ.prod isOpen_univ)
  reg := Scripted.writes.reg.comp RegularOn.id.snd (fun _ _ => trivial)
  period x _ i := by
    simp only [raw, VR.still, Prod.snd_add]
    rcases x with ⟨t, a, β⟩
    simp [Scripted.writes.period]
  jet := by
    exact ⟨0, _, fun x _ => (Scripted.writes.jet x.2).comp_snd (fun _ h => dirs_flag h)⟩
  quiet _ _ _ hx := Scripted.writes.quiet hx.2

wvariable AddressOK Issued LongitudeLaw Master.Law Drawn Zoned WindingPlacement.ArcOK

lemma launch {l : VR.Stage} (e : l.stream = stream) : l.Launch screen := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [e]
  · exact feed.signal
  · exact feed.rates
  · intro x
    change VR.Decay fun z => raw (photo (VR.cycle x z))
    simp_rw [photo_cycle]
    exact decay _
  · exact fun _ => bound _
  · rintro ⟨x, β⟩ hx
    change picture.potential (x, Stage.reed.phase x + β) ≠ 0 at hx
    exact (AddressOK.bound (Scripted.writes.shelf hx).1).trans (by tfast)
  · rintro ⟨x, β⟩
    rw [VR.Stage.η, e]
    intro h
    rcases Scripted.flux (β := β) (x := x) h with ⟨a, b|b⟩
    · exact Or.inl (Drawn.angle ⟨a, b⟩)
    · exact Or.inr (Drawn.quiet ⟨a, b⟩)

end

/-!
### Lens lanes

On screen: either quiet-lane residual or, in a signed sector,
lane marker and alignment of the frame normal.
-/
section
variable [Scale]

lemma slack {x y w : 𝓡} (hw : 0 < w) (h : |y| ≤ 0.41 * w) (d : ‖x - y‖ < ‖w‖) :
    |x| ≤ 0.9 * w := by
  have v : |x - y| ≤ 4⁻¹ * w :=
    (col_abs_lt (by positivity) (by simpa using d)).le
  rw [← sub_add_cancel x y]
  refine (abs_add_le ..).trans ((add_le_add v h).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) hw.le

wvariable Ticket.Seat StationLaw ReferenceMotion.Plate.OnScreen Drawn

lemma aligned {l : VR.Stage} (e : l.frame = Ticket.L)
    (c : ∀ x ∈ arena, ‖l.origin x - hor (Ticket.hat x)‖ < ‖Ticket.w‖)
    (x) (hx : screen.C x ≤ 0.4) :
    (|l.origin x 0 - 4 * Ticket.w| ≤ 0.9 * Ticket.w ∧ |l.origin x 1| ≤ 0.9 * Ticket.w) ∨
    (screen.W (x 2) ≤ -0.4 ∧ l.frame (x 2) 0 = screen.axis (screen.lane (x 2))) := by
  have a := Drawn.patch.on (hx.trans (by norm_num))
  by_cases q : ∀ j, WindingPlacement.phase (x 2) ∉ WindingPlacement.halo j
  · left
    obtain ⟨h, k⟩ := Ticket.Seat.quiet (arena_disk a) q
    refine ⟨slack Ticket.Seat.w_pos h ?_, slack Ticket.Seat.w_pos k ?_⟩
    · rw [sub_sub_sub_cancel_right]
      exact (norm_le_pi_norm _ 0).trans_lt (c x a)
    · exact (norm_le_pi_norm _ 1).trans_lt (c x a)
  right
  push Not at q
  obtain ⟨j, h⟩ := q
  obtain ⟨w, lane⟩ := Drawn.halo a h
  refine ⟨w.trans (by norm_num), ?_⟩
  rw [lane, e, Drawn.axis]
  have f (v) : Ticket.L (x 2) 0 ⬝ᵥ v = row j ⬝ᵥ v := by
    change (Ticket.L _ *ᵥ v) 0 = _
    rw [Ticket.Seat.dir h, StationLaw.rotation]
  funext i
  simpa [dotProduct_single] using f (Pi.single i 1)

end

/-! ### Through the second tour -/

section
wvariable Drawn Bright Clear

lemma paint : cart.Painted screen where
  patch := Drawn.patch
  tight _ h := (Drawn.tight h).2
  leg := Bright.look
  station := Clear.look
  zero _ := rfl
  fades := Clear.fades
end

open VV.Carriage

section
wvariable ReelClock.Scheduled ReelClock.OK

lemma inside : ReelClock.span ⊆ suffixTime := by
  intro t h
  exact ⟨Ports.Icc_subset_hours ⟨ReelClock.OK.pos.le.trans h.1,
      h.2.trans_eq ReelClock.Scheduled.finish⟩,
    subset_thicken (Real.exp_pos _) (ReelClock.Scheduled.entrance.symm.trans_le h.1)⟩
end

end Project

open Project Nominal Tracery VV.Carriage

public theorem printing : WStep
    (HarmonicTransfer.FarApart GridOK ReelClock.Scheduled ReelClock.OK Ticket.Seat
    AddressOK ReferenceMotion.Plate.OnScreen WindingPlacement.ArcOK
    Master.Law Location StationLaw Zoned Drawn Issued LongitudeLaw
    VV.Finish Playing Bright Clear Scripted
    Ready Footage Recorded Depth₂ QMandate PortMandate)
    (Inventory Inventory.OK Inventory.Lined StageSet Review : Printed) := by
  filter_upwards
  intros
  obtain ⟨q, spot⟩ : ∃ q, cart.Spotted screen q := ⟨_, Locator.seen _⟩
  have full := VV.Finish.see (Playing.rolls Filtered.hue) paint
  have lens := VV.Finish.aim (Playing.rolls Filtered.hue) spot stream
  let this : Inventory := {
    s := screen
    I := suffixTime
    Ω := arena
    R := d₂ true 0
    y := cart.movie Projector.tour
    l := stage q Projector.tour stream
  }
  have o : Inventory.OK :=
    ⟨⟨Drawn.patch, Ports.hours_open.inter (LaunchDepth.Track.open_suffixBand t2 _).isOpen,
      full.look, Project.launch rfl, lens.focus⟩, inside⟩
  have l : Inventory.Lined :=
    ⟨congrFun Drawn.freq, aligned rfl (fun _ => lens.origin)⟩
  exact ⟨this, o, l, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, full, lens⟩⟩

public theorem focus : WStep
    (HarmonicTransfer.FarApart Relay.Helm.Aligned Zoom MarkerLaw Zoned Drawn StageSet)
    (: Telephoto.OK) := by
  filter_upwards with p
  intros
  constructor
  · rw [Zoom.focus, Relay.Helm.Aligned.focus]
    exact MarkerLaw.focus_regular
  · rw [Zoom.focus, Relay.Helm.Aligned.focus]
    exact fun z => (MarkerLaw.deriv z).trans (by tfast)
  · rw [StageSet.screen, Zoom.focus, Relay.Helm.Aligned.focus]
    intro x hx z hz
    exact Zoned.level (Drawn.marker (hx.trans (by norm_num))) z (hz.trans (by tfast))

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
