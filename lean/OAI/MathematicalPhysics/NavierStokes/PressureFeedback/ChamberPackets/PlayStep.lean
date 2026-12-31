module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SceneryStep
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Planchet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.Frames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Growth

/-!
# Alignment steps for nominal scenery

The clock is aligned up front (it precedes even inventory).
After the scenery is built and upgraded, we finish verifying
its correspondence with the Col seats and with the
entrance (Cauchy hand-off and the registering lens).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise FastVector

/-! ## Installing the nominal clock -/

section

open Cadence LayerGeneration HarmonicTransfer ReelClock

theorem installClock :
    WStep (View.Booked View.Scene) (ReelClock Scheduled Fixed : ReelClock.OK) := by
  filter_upwards
  intros
  let _ : ReelClock :=
    ⟨t2.gate nodeF, Slot.last, (fun i => (Premiere.program i).f), PhysicalCascade.lastTime⟩
  refine ⟨‹ReelClock›, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  have ha : Represents a ent := by
    change Represents a (t2.gate nodeF)
    rw [← View.Scene.f]
    exact View.Booked.seats.f
  have hb : Represents b fin := Slot.represents_physLast
  have pos : 0 < ent := by
    rw [← fixed_zero]
    refine (fixed_lt.mpr (show (0 : ℝ) < 0.18 by norm_num)).trans_le ((represents_fixed _).le ha ?_)
    filter_upwards [View.Booked.seats.clear] with i hi
    obtain ⟨l, m, r', -⟩ := hi.ok.timeline
    exact l.trans (m.trans r')
  have hi : ent ≤ 1 :=
    ha.le Represents.one (View.Booked.seats.clear.mono fun _ h =>
      h.ok.timeline.2.2.2.trans (by norm_num))
  have lt : ent < fin := hi.trans_lt Slot.one_lt_last
  exact ⟨ha, hb, pos, lt, Slot.last_lt_two⟩

end

/-! ## Footage in a seat -/

open Backstage Scenery

section

open Cage VX Theater Inventory ReelClock Cargo

variable [Params] [Scale] [ReelClock] [Inventory] [Relay.Helm] [Theater]
variable [Inventory.Backs]

variable [RawSet] [Inventory.Released] [Inventory.OK]

private lemma muted_phase {t : 𝓡} (ht : t ∈ span) {x : AsymptoticVector3}
    (hx : x ∈ scene.g.W) (β : VR.Ang) :
    scene.muted.Y (t, x, scene.g.phase x + β) = y.mute.Y (t, x, β) ∧
    scene.muted.F (t, x, scene.g.phase x + β) = y.mute.F (t, x, β) ∧
    scene.muted.η (x, scene.g.phase x + β) = l.muted (x, β) := by
  have hx' := OK.ready.patch.on ((Backs.marked.work hx).trans (by norm_num))
  rw [Released.mute.mean _ ⟨OK.inside ht, hx', trivial⟩]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg
    (Analysis.AsymptoticField.intervalIntegral 0 1) (funext fun u => ?_)
  · dsimp [Relay.Deck.cycle, VR.cycle]
    rw [add_assoc]
    exact (Backs.actual_phase ht hx _).1
  · dsimp [Relay.Deck.cycle, VR.cycle]
    rw [add_assoc]
    exact (Backs.actual_phase ht hx _).2
  · dsimp
    rw [add_assoc]
    exact Backs.marked.curl _ hx _

variable [ReelClock.OK] [Weft]

private lemma seated (r : Take) : Seats scene r.cam r.staff := by
  have m := Backs.marked
  constructor
  · rw [Backs.enter]
    exact OK.represents_a
  · rw [Backs.stop]
    exact OK.represents_b
  · intro X x hr hx
    exact r.collarC.inside hr (m.work hx) _
  · intro X hx
    obtain ⟨x, hr⟩ := r.capture (r.active_core hx)
    refine ⟨x, ?_, hr⟩
    change (Ev i, X i ∈ (r.cam i).A 200 ∨ X i ∈ (r.cam i).B 200) at hx
    rcases holds_or.mp hx with h | h
    · exact m.a (r.collarA.trap hr h)
    · exact m.b (r.collarB.trap hr h)
  · exact fun hr h => m.lanes (r.collarA.trap hr h)
  · intro X x hr h D d hd hop
    have hx := r.collarA.trap hr h
    rw [m.phase hx d hop]
    have hw := OK.ready.patch.screen.a (hx.trans (by norm_num))
    exact r.phase hr (hw.2.trans (by norm_num)) hd
  · intro T t X x B β ht hr hx hb
    have time := At.of_interval ht.1 ht.2
    obtain ⟨hy, hf⟩ := Backs.actual_phase time.mem hx β
    dsimp only
    rw [hy, hf, m.curl _ hx β]
    exact r.poseFull time (.of_represents hb) hr ((m.work hx).trans (by norm_num))
  · intro T t X x B β ht hr hx hb
    have time := At.of_interval ht.1 ht.2
    obtain ⟨hy, hf, he⟩ := muted_phase time.mem hx β
    dsimp only
    rw [hy, hf, he]
    exact r.poseMuted time (.of_represents hb) hr ((m.work hx).trans (by norm_num))

end

theorem takeSeat :
    WStep (Stitched Inventory.OK Inventory.Released ReelClock.OK Inventory.Backs) (: Stalls) := by
  filter_upwards
  intros
  obtain ⟨r, rfl⟩ := take_exists
  let _ := r.scene
  exact ⟨seated r⟩

/-! ## Lens billing for the nominal scenery -/

open LayerGeneration VX IV Inventory ReelClock

section

open Cage RawSet

private def billedLens [Params] [Scale] [RawSet] (i) :=
  (v i).aim (FourierSynthesis.index i)

variable [Params] [Scale] [ReelClock] [Inventory] [RawSet] [Weft] [Inventory.Released]
variable (r : Take)

private lemma aimed [Ticket] [Inventory.Lined] :
    FourierSynthesis.AimView r.cam billedLens := by
  constructor
  · intro j
    rw [← Lined.freq]
    exact Released.plays.window.K j
  · exact .of_forall fun _ => rfl
  · intro X head
    obtain ⟨x, hr⟩ := r.capture head
    have hc := r.collarC.trap hr head
    have hl : x ∈ VR.lit s := hc.trans (by norm_num)
    rcases Lined.lane x hc with m | ⟨hw, hf⟩
    · exact .inl ⟨_, Released.plays.lens.origin hl hr, m⟩
    right
    constructor
    · exact r.collarW.inside hr hw _
    intro j
    refine ⟨_, (Released.plays.lens.map hl hr (vrep_unitVec j)).comp 0, ?_⟩
    rw [Matrix.mulVec, hf]
    rw [show asymptoticUnitVec j = PlanarIsometry.hor
      (asymptoticUnitVec j.castSucc) by ext h; fin_cases h <;> fin_cases j <;> rfl]
    exact r.axis hr (hw.trans (by norm_num)) (vrep_unitVec _)

variable [ReelClock.OK] [Inventory.OK]

/-- Wall labels are actual entrance positions. -/
private lemma refEntrance (h : Ev i, (r.staff i).Primed (r.cam i))
    {X : RepresentativeSequence R3} {x : AsymptoticVector3}
      (hr : VRep X x) {l} (head : Ev i, X i ∈ (r.cam i).C l)
    (hl : l ∈ levels := by constructor <;> norm_num) :
    VRep (fun i => (r.cam i).e (X i)) (y.Y (ent, x, 0)) := by
  have hc := r.collarC.trap hr head hl
  refine VRep.congr (r.poseFull entry (.of_represents Represents.zero) hr hc).1 ?_
  filter_upwards [head, h] with i hi hp
  have ep := (hp.woven.panel.flat ((r.staff i).a) 0 (hp.ok.C.mono hl.2 hi)).eq_of_nhds
  rw [show slice ((r.staff i).Y _) 0 = id from hp.woven.initial] at ep
  exact ep.symm

end

open Cage Main.Downbeat

theorem playbill :
    WStep (Stitched Seated ReelClock.OK Inventory.OK Inventory.Released
      Timed ReelClock.Fixed Portico Fortified FinalInsertion.Gallery.Flame
      Venue.Ap Cache.Pins Prepares
      Inventory.Passage Inventory.Lined Ticket.Seat FourierSynthesis.Seats
        FourierSynthesis.Built FinalInsertion.Master.Law
      View.Booked)
      (: Playbill) := by
  filter_upwards [eventually_isSeparated, provided_ready] with p sep ready
  intros
  obtain ⟨r, rfl⟩ := take_exists
  let _ := r.scene
  have room : Ev i, 100 * (Cache.p i).seat ≤ (c i).radius ∧
      100 * (c i).radius ≤ (Premiere.program i).L := by
    filter_upwards [Portico.good, Venue.Ap.length, Prepares.length, Cache.Pins.has,
      holds_mul_scalePower_le (show p.S 235 < HarmonicTransfer.Ex.N * p.S 232 by separate) 100,
      holds_mul_scalePower_le (show HarmonicTransfer.Ex.N * p.S 232 < p.S 218 by separate) 100]
      with i hi hv hl hp lo up
    rw [hi.radius, hl, TierBudgets.seat, hp.at_70000]
    exact ⟨lo, up.trans_eq hv.symm⟩
  have h : Ev i, (r.staff i).Primed (r.cam i) := Seated.primed
  constructor
  · refine ⟨billedLens, {
      seats := View.Booked.seats
      burns := Passage.burns
      frame := ?_
      mimics := ?_
      path := ?_
    }⟩
    · filter_upwards [ready, h, room, FourierSynthesis.aim (aimed r), Released.plays.ok]
        with i _ primed room aim ok
      have model := primed.display
      exact ⟨model.1, room, ok.frame .., ok.coated .., aim, model.2⟩
    · intro Y y h
      rw [FinalInsertion.Gallery.Flame.same]
      have r : Represents ReelClock.a View.S.f := by
        rw [Fixed.entrance]
        exact View.Booked.seats.f
      have v := Fortified.vorticity r (OK.times.mono fun _ h => ⟨le_rfl, h.2.1.le⟩)
      refine (v.repOn trivial h).congr ?_
      filter_upwards [Portico.good] with i hi
      rw [launch, hi.initial, Timed.a]
    · intro X y' x' head hy hx
      obtain ⟨x, hr⟩ := r.capture head
      have hc := r.collarC.trap hr head
      have hl : x ∈ VR.lit s := hc.trans (by norm_num)
      rw [hy.eq (refEntrance r h hr head), hx.eq (Released.plays.lens.sample hl hr)]
      exact Passage.path x hc
  · intro y' hy
    obtain ⟨x, hx, rfl⟩ := Passage.locker hy
    obtain ⟨X, hr⟩ := VRep.exists_rep x
    have act : Ev i, X i ∈ (r.cam i).A 0 ∪ (r.cam i).B 0 := by
      rcases hx with h | h
      · exact (r.collarA.inside hr h 0).mono fun _ g => Or.inl g
      · exact (r.collarB.inside hr h 0).mono fun _ g => Or.inr g
    exact ⟨_, refEntrance r h hr (r.active_core act), act.mono fun _ g => mem_image_of_mem _ g⟩

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
