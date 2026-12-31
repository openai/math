module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Spin
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ascent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Visit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.SeedResponseWire
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Line
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Traverse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set FinalInsertion NonlinearStack SymbolAlgebra Cadence Sharp Relay
open Vertical DifferentialLayer
open Relay.Helm Leader.Forecast
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Full-watch probe tuning

Split on activity at a label and angle:
* Where the final shear can appear, we're on a port and lit. Thus
  the chosen panel along the shear angle has the tuning guarantee
  (from `Exhibit`).
* Otherwise the gate keeps that panel constant along the shear
  angle. Use the no-shear estimate with the panel's axial geometry
  from the stock for vertical estimates.
-/

namespace Through

wvariable Sailing
variable {x : AsymptoticVector3} {θ : FinalInsertion.Ang}

/-- Nothing changes along this final-slot angle. -/
lemma blank (hx : x ∈ deck.lanes) (off : ¬Active 14 (x, θ)) {t} (ht : t ∈ deck.span) (y) :
    FinalInsertion.read Chosen.flight.F 17 (t, x, Panel.track θ y) =
      FinalInsertion.read Chosen.flight.F 17 (t, x, θ) := by
  let a : FinalInsertion.Ang := Pi.single (17 : Index) (y - θ 17)
  have delta : changes 14 a := fun k hk => Pi.single_eq_of_ne
    (show k ≠ 17 from fun h => hk (h.symm ▸ rfl)) _
  have pass : (x, θ) ∈ Gates.main (slot 14) a := by
    by_contra h
    exact off ⟨a, delta, h⟩
  have stock := Sailing.depot
  have pref := stock.path.pref stock.ok 17
  have hp : (t, x, θ) ∈ Room.world.S :=
    ⟨stock.room.times ht, stock.room.lanes hx, trivial⟩
  exact Prod.ext (Matrix.ext fun i j => (pref.1 i j).2 _ hp 16 a (.inl pass))
    (Matrix.ext fun i j => (pref.2 i j).2 _ hp 16 a (.inl pass))

wvariable StationLaw Location Agreement Exhibit Lights LongitudeLaw Issued
  Keeper Zoned Helm.Aligned Fitted

lemma active (hx : x ∈ deck.lanes) (h : Active 14 (x, θ)) :
    let p := panel Chosen.flight x
    Vertical.Tuned deck.toWatch (ship.reed.axis (x 2)) (ship.focus (x 2))
      (fun t y => p.G 17 (Panel.track θ y) t)
      (fun t y => p.B 17 (Panel.track θ y) t) := by
  have hz : (x, θ) ∈ (flag false).S := ⟨Sailing.depot.room.lanes hx, trivial⟩
  have lit := (Keeper.lights_active 14 _ hz h).trans_ne one_ne_zero
  obtain ⟨j, hj⟩ := mask_port hz lit
  have axis : Stage.reed.axis (x 2) = e j := axis_station hj
  rw [panel_eq, fits, Helm.Aligned.reed, Helm.Aligned.focus, axis]
  exact chosen_tuned hj lit

wvariable HarmonicTransfer.FarApart Checked

theorem law [Cell.VelocityTheory] : Nib.Axle := by
  intro x hx θ e p t ht m hm
  by_cases h : Active 14 (x, θ)
  · have w (s) : exp (ship.rise s x) = ‖rise (ship.focus (x 2)) s‖ :=
      Real.exp_log (zero_lt_one.trans_le (one_le_norm_rise ..))
    simp_rw [w]
    exact (active hx h).std t ht m hm 0 (norm_zero.trans_le (Real.exp_pos _).le)
  obtain ⟨_, round⟩ := Checked.path
  have r := round x hx
  let watch : Watch := ⟨deck.start, t⟩
  have sub : watch.span ⊆ deck.span := Icc_subset_Icc le_rfl ht.2
  have still := Cell.VelocityTheory.law.still (r := watch)
    (F := p.F 17 θ) (B := p.B 17 θ)
    (Sailing.ready.reed.unit (x 2))
    (fun _ hs =>
      ⟨r.det _ _ _ (sub hs), r.axial _ _ _ (sub hs), r.cost _ _ _ (sub hs)⟩)
    (fun s => exp (ship.rise s x)) (fun _ _ => Real.exp_pos _) m hm
  apply still.congr <;>
    rw [show p = _ from panel_eq _ _] <;>
    intro s hs y <;>
    simp only [Panel.G, Leader.panel] <;>
    rw [blank hx h (sub hs) y]

end Through

/-!
## Replaying the final-slot cell calibration

We have line data for each play: actuator spark in the form
Echo needs (`Actuates`), signal prescription matched exactly
to the color/feedback calculation (`Airplay`), and dual rays
including a calibrated solver (`RecordedFilm`). First check the
prescription and the seed, and that we can move the data to the
other workspace (support in lanes).
-/

namespace Replay

open LocalProgram
open SeedResponse (Cinema Studio)

section
wvariable Actuates Sponsored Airplay

/-- The signal law, driving the dial's prescribed root stress,
and the actuator spark (momentum launch). -/
lemma prescription {β d} (h : Play β d) :
    ∃ s, (picture β d s).Print deck (score true) Chosen.flight ∧
      (picture β d s).Writes deck (dial β d) := by
  obtain ⟨s, good, sign⟩ := Airplay.matches_act h
  refine ⟨s, good, ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_left h.nonneg (Real.one_le_exp (Params.B_pos _ _).le)
  · intro q _ t _
    exact congrArg (· • asymptoticUnitVec 2) (Actuates.fires h q)
  · intro M S eq
    change Panelist.native β M S
    rw [Sponsored.native]
    exact sign M S eq

end

section
wvariable Bound Chosen Radio Apt.Signed RecordedFilm

/-- The velocity readout (unlike pressure) in the change from
parcel unknowns does not depend on the earlier frame. -/
lemma launch (β) : (tape β).velocity (score true) Chosen.flight = FinalInsertion.seed := by
  have v : Chosen.flight.v Relay.last = (Shelf.cup (slot 14)).v (Shelf.m (slot 14)) :=
    congrArg₂ SingleAngleGeometry.v (chosen_slot 14).1 (chosen_slot 14).2
  rewrite [SeedResponse.Tape.velocity, v, cells, ← RecordedFilm.nominal,
    FinalInsertion.seed, Apt.Signed.shape]
  have eq (c : DifferentialLayer.Cell Room.world.Sym) (F G y z) :
      (Cell.fromLag c F y z).1 = (Cell.fromLag c G y z).1 := rfl
  exact congrArg (SeedResponse.scale • ·) (eq last (Chosen.flight.F 16) (Shelf.lead 16) _ _)

end

section
wvariable Loud Broadcast HarmonicTransfer.FarApart

lemma amps {β d} (h : Play β d) {q} (hq : q ∈ (tape β).live) :
    ‖(tape β).plus q‖ ≤ Studio.cost ∧ ‖(tape β).minus q‖ ≤ Studio.cost ∧
    ‖(tape β).actuator q‖ ≤ Studio.cost * d := by
  have le : cap 802.5 ≤ Studio.cost := by trop []
  simp only [tape, indicator_of_mem hq.1]
  have le1 := (mul_one _).trans_le le
  exact ⟨(Loud.plus.bound q hq.1).trans le1, (Loud.minus.bound q hq.1).trans le1,
    ((Loud.drive h).bound q hq.1).trans (mul_le_mul_of_nonneg_right le h.nonneg)⟩

end

section
wvariable Location Zoned Keeper Helm.Aligned Loud Shelf Broadcast

lemma mobile {c} (r : Reel c) {β d} (h : Play β d) :
    (tape β).Mobile deck Room.world where
  X := rfl
  Y := rfl
  live _ hx := by rw [Helm.Aligned.lanes]; exact ⟨live_lane hx.1.1 hx.1.2, trivial⟩
  off q _ _ quiet := by
    have zero {f r} (a : Plays f r) : (flag false).S.indicator f q = 0 := by
      refine indicator_apply_eq_zero.mpr fun hq => ?_
      by_contra ne
      exact quiet ⟨hq, a.live q hq ne⟩
    exact ⟨zero Loud.plus, zero Loud.minus, zero (Loud.drive h)⟩
  ink := r.ink h
  blank _ hoff _ := r.blank (by rw [← Helm.Aligned.lanes]; exact hoff.2)
  probe := by
    simp only [Location.da, tape, ite_eq_left (show 17 ≤ Relay.probe from by decide), norm_cpowN]
    exact Real.one_le_exp (Params.B_pos _ _).le

end

/-!
### Film and the chosen final stroke

On live lines we have to identify the geometry and the stroke used
in calibrating the solver. Use that we're on a port and the label
and earlier angles do not change along the line: thus both the
chosen-film identification and the geometry of this calibration
scene apply. Take some care to also get the shear velocity itself
and its second angle derivative, used to express the mixed stress.
-/

open FinalInsertion.Room

wvariable Chosen Bound Broadcast Marker Act HarmonicTransfer.Material.Farm
  LaunchLabels.Address HarmonicTransfer.BufferedCylinder.Day Stage Gates
variable {z u : Position} {s : Cell.Scene} (n : Negative s z)
include n

section
wvariable Location StationLaw Agreement
/-- Frames can be read right off the rehearsal over these ports. -/
lemma twin (label : z.1 = u.1) {i t} (hi : 2 ≤ i) (ht : t ∈ world.U) :
    world.pathM u (Chosen.flight.F i).1 t = world.pathM u (Shelf.lead i).1 t ∧
    world.pathM u (DifferentialLayer.beta (Chosen.flight.F i)) t =
      world.pathM u (DifferentialLayer.beta (Shelf.lead i)) t := by
  obtain ⟨j, hj⟩ := n.port
  have a := chosen_path (z := u) (label ▸ hj) (hours ▸ ht) hi
  rw [Bound.lead] at a
  exact ⟨congrArg Prod.fst a, by rw [World.path_beta, World.path_beta, a]⟩

end

wvariable Sailing

lemma match_stroke (y) :
    Stroke.Match world.U (Chosen.flight.stroke Relay.last (filmSeat.place z 0 y)) (s.stroke y) := by
  change Stroke.Match _ ((Chosen.flight.cup (slot 14)).stroke (Chosen.flight.m (slot 14)) _) _
  rw [(chosen_slot 14).1, (chosen_slot 14).2]
  exact (n.clasp 0 y _ Sailing.depot.ok.world.start).stroke

/-- Intrinsic shear velocity in the pre-frame.
The matrix here depends on time, not on angle. -/
lemma instant (hz : z ∈ (flag false).S) (y) {t} (ht : t ∈ world.U) :
    let u := filmSeat.place z 0 y
    world.pathV u (Chosen.flight.v Relay.last) t =
      (s.flash 0).L t *ᵥ ((s.P y / α₂) • asymptoticUnitVec 2) := by
  intro u
  have path := Sailing.depot.path
  have stat := path.station Sailing.depot.ok Relay.last
  have read : world.pathV u (Chosen.flight.m (slot 14)) t = _ :=
    (congrArg (fun m => world.pathV u m t) (chosen_slot 14).2).trans (n.clasp 0 y t ht).mark
  have hu : u.1 ∈ world.W := hz.1
  refine (stat.intrinsic (m := Chosen.flight.m Relay.last) (path.zero _)
    hu (path.launch _).tones ht).trans ?_
  have fit := match_stroke n y
  refine congrArg₂ _ ?_ read
  change (Chosen.flight.stroke Relay.last u).L _ = _
  rw [Stroke.L, Stroke.K, fit.F ht, fit.k]
  rfl

section
variable (hz : z ∈ (flag false).S) (base : filmSeat.base z = z)
include hz base

/-- Along the Y fiber the shear was exactly P times a common matrix.
Thus its second-angle derivative has the same projected form with
P replaced by edge. -/
lemma edge {t} (ht : t ∈ world.U) (y) :
    world.pathV (filmSeat.place z 0 y)
        (world.daAngle 17 ∘ world.daAngle 17 ∘ Chosen.flight.v Relay.last) t =
      (s.flash 0).L t *ᵥ ((s.edge y / α₂) • asymptoticUnitVec 2) := by
  rw [Matrix.mulVec_smul]
  let visit y : SeedResponse.Visit filmSeat world :=
    ⟨⟨Sailing.depot.ok.world, by change (18 : Index) ≠ 17; decide⟩,
      z, ⟨hz.1, base⟩, t, y, ht⟩
  let traces (p : 𝓡 → 𝓡) (v : DifferentialLayer.Vec world.Sym) :=
    ∀ y, world.pathV (filmSeat.place z 0 y) v t =
      ((p y / α₂) • ((s.flash 0).L t *ᵥ asymptoticUnitVec 2))
  have start : traces s.P (Chosen.flight.v Relay.last) := by
    intro y
    have val := instant n hz y ht
    dsimp only at val
    rw [Matrix.mulVec_smul] at val
    exact val
  have lift {p q : 𝓡 → 𝓡} {v} (d : ∀ y, HasDerivAt p (q y) y) (h : traces p v) :
      traces q (world.daAngle 17 ∘ v) := by
    intro y; funext i
    have dY : HasDerivAt (fun y => world.pathV (filmSeat.place z 0 y) v t i)
        (world.pathV (filmSeat.place z 0 y) (world.daAngle 17 ∘ v) t i) y :=
      (visit y).dY (v i) 0
    apply dY.unique
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (((d y).div_const α₂).mul_const _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => congrFun (h y) i)
  exact lift n.ready.dW (lift n.ready.dP start) y

wvariable Antenna Location StationLaw Agreement HarmonicTransfer.FarApart
variable {β : Ports.Line}
variable [Cell.VelocityTheory] {d : ℝ} {sig : AsymptoticVector3 → Flight.Signal Index 16}

lemma looks {t} (ht : t ∈ world.U) (y) :
    let studio := (picture β d sig).studio ship deck world
    let u := filmSeat.place z 0 y
    studio.Looks (score true) Chosen.flight z t y u (studio.film z).tri
      (world.pathM u (Chosen.flight.F 16).1 t) := by
  intro studio u
  have c : Clasp s u t y := n.clasp 0 y t ht
  have pre := twin n (u := u) rfl (show 2 ≤ 16 by decide) ht
  have post := twin n (u := u) rfl (show 2 ≤ 17 by decide) ht
  have vel := Cell.VelocityTheory.law.shear n.ready t ht y
  have path : world.pathV u (Chosen.flight.v Relay.last) t = _ := instant n hz y ht
  have film : studio.film z = s.film := n.film
  rewrite [film, pre.1, c.pre]
  exact {
    valid := Loom.mount_valid n.ready.unit _
    perp := rfl
    wx := c.wx true
    wy := c.wy true
    pre_axis := (congrArg (· *ᵥ s.tri.d) pre.2).trans c.axial
    F := by rw [film]; exact (post.1.trans c.frame).symm
    B := by rw [film]; exact (post.2.trans c.post).symm
    B_axis := by
      rw [film]
      change crossHat (_ • s.tri.d) *ᵥ s.tri.d = 0
      rw [crossHat_mulVec, ← cross_anticomm, map_smul]; simp
    v := by rw [film]; exact congrArg (s.F t *ᵥ ·) path.symm
    v_axis := by rw [film]; exact vel.plane
    v'' := by rw [film]; exact congrArg (s.F t *ᵥ ·) (edge n hz base ht y).symm
    edge := by rw [film]; exact vel.edge.symm }

end

wvariable Antenna

/-- The post-Gram variation used in calibration is exactly
the geometric one: carry across the chosen stroke, as the
strokes even agree on the whole workspace interval. -/
lemma dG {t} (ht : t ∈ world.U) {β d sig} {M : 𝓡 → AsymptoticMatrix3} :
    ((picture β d sig).studio ship deck world).dG Chosen.flight z M t = s.dG M t := by
  let studio := (picture β d sig).studio ship deck world
  have f : studio.film z = s.film := n.film
  funext y
  have m := match_stroke n y
  have e : (Chosen.flight.stroke Relay.last (filmSeat.place z 0 y)).carry world.start M t =
      (s.stroke y).carry world.start M t :=
    m.carry Sailing.depot.ok.world.ord Sailing.depot.ok.world.start ht (fun _ _ => rfl)
  exact congrArg₂ SeedResponse.metric (congrArg (fun f => f.F t y) f)
    (e.trans (congrArg (fun a => (s.stroke y).carry a M t) n.start.symm))

/-!
### Assembly

`fits`: the solver must work even with source data on the
cast workspace. This is offered by a reel. It phrases calibration
in terms of the original film, so agreement of the stroke and
post-Gram variation lets us transfer it immediately.
`shines`: lines, staging, chamber geometry.

Thus Echo can replay, giving the formal response on the cast.
-/

omit n
wvariable Helm.Aligned

variable {c : Position → Cell.Scene} {β : Ports.Line}
  {d : ℝ} {sig : AsymptoticVector3 → Flight.Signal Index 16}

section
wvariable Fitted

lemma fits (r : Reel c) {b} :
    (picture β d sig).Fits ship deck (score true) Chosen.flight b := by
  intro w s f cast src ink off
  have time : deck.stop = showtime.stop := Fitted.stop
  have rwnd : Rewind w := {
    ok := cast.world
    start := cast.launch
    stop := time ▸ cast.stop_mem
    lanes := by rw [← Helm.Aligned.lanes, cast.W]; exact cast.lanes
    times := cast.times
    widths := cast.widths
    cover := by rw [← Helm.Aligned.lanes]; exact fun h e a => cast.cutover h e a
  }
  obtain ⟨z, written, ok⟩ := r.fix w rwnd src ink off
  rw [time]
  refine ⟨z, written, fun q hq => ?_⟩
  have h := ok q hq.2.2 hq.2.1
  refine ⟨h.1, fun M hm tr => ?_⟩
  have cf := h.2 M hm tr
  have neg := r.negative hq.2.2.1 hq.2.2.2
  have e : EqOn (((picture β d sig).studio ship deck world).dG Chosen.flight q M)
      ((c q).dG M) w.U := fun _ ht => dG neg (cast.times ht)
  exact cf.congr fun _ ht => congrFun (e ht)

end

wvariable Location StationLaw Agreement Zoned Keeper Loud HarmonicTransfer.FarApart
variable [Cell.VelocityTheory]

lemma shines (r : Reel c) (p : Play β d) :
    (picture β d sig).Shines ship deck (score true) Chosen.flight where
  mobile := mobile r p
  looks _ h _ ht := looks (r.negative h.2.2.1 h.2.2.2) h.2.2.1 h.2.1 ht
  waves q h := by
    simp only [Ship.rise, Helm.Aligned.focus]
    exact (r.negative h.2.2.1 h.2.2.2).waves.trim Subset.rfl (by trop [])
  amps _ h := amps p h.2.2

wvariable Fitted Actuates Sponsored Airplay Apt.Signed RecordedFilm

lemma accepted (axle : Nib.Axle) : Accepted where
  admits b _stop h := axle.admits b h
  answers b {β _} p := by
    obtain ⟨c, r⟩ := RecordedFilm.reels
    obtain ⟨sig, image, bill⟩ := prescription p
    rw [← launch β]
    exact SeedResponse.answers Sailing.ready Sailing.depot (shines r p) image (fits r) bill
  vertically := Actuates.vertically

end Replay

public theorem accept [Cell.VelocityTheory] :
    WStep (HarmonicTransfer.FarApart Location Zoned StationLaw Bound Keeper Loud
      Agreement Sailing Fitted Helm.Aligned Airplay
      Actuates Sponsored RecordedFilm Apt.Signed
      Issued LongitudeLaw Lights Exhibit Checked)
      (: Accepted) := by
  filter_upwards
  intros
  exact Replay.accepted Through.law

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
