module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Express
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Cleared tracks

Putting on the tail trajectory, the through journeys and the parking
journey. We have solved on passives at the parking launch (where they
directly access the first winding). The trim of that whole-through journey
at the parking launch gives us the tail on active lanes. So we can use
ordinary docket accounting on active lanes for the whole second winding.

We certify the motion even on the expanding workspace over
which we will invoke the K solver. We check the deployment bill by splitting off
previous coupons and paying the charge itself with the earned + late
charge sum. Finally we also stitch a second trajectory from V
through all passives — the first rotor tour.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback
open BufferedCylinder (Day Hall Signal)
open scoped FastCol

open Cleared Repinning WindingPlacement Ports
open HarmonicTransfer (FarApart)

namespace Voyage
open scoped Matrix

section
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Act] [Encore] [Material.Farm] [Cleared]

theorem late (σ i) : EqOn (Y σ i) (tail σ) (rear ×ˢ workspace) :=
  fun _ h => ite_eq_left h.1

/-- On rear every cleared path is the parking path in the same angle offset. -/
theorem late_station (σ i) :
    EqOn (Y σ i) (Y σ t2.m) (rear ×ˢ workspace) :=
  (late σ i).trans (late σ _).symm

end

wvariable Itinerary

theorem rear_late {i} (hi : i ≤ t2.m) : rear ⊆ (LaunchDepth.Track.screen t2) i :=
  subset_union_right.trans (Itinerary.cover hi).symm.subset

theorem pad : Sloop.piece t2.m = fore t2.m := by
  rw [Itinerary.piece_eq le_rfl]
  exact congrArg (· ∩ Sloop.half) passage.station

wvariable Bonded

theorem parking (σ) :
    EqOn (Y σ t2.m) ((pass σ).row t2.m) (Sloop.piece t2.m ×ˢ workspace) := by
  intro z h
  unfold Cleared.Y
  split
  · exact (Bonded.overlap σ ⟨⟨‹_›, h.1⟩, h.2⟩).symm
  · obtain ⟨a, b, _⟩ := Itinerary.route_ok.select_spec le_rfl (pad.subset h.1).1
    exact congrArg (fun i => (pass σ).row i z) (b.antisymm a)

section
wvariable Express

theorem early (σ) {i} (hi : i ≤ t2.m) :
    EqOn (Y σ i) ((pass σ).fast i) (fore i ×ˢ front) := by
  intro z hz
  unfold Cleared.Y
  split
  swap
  · rfl
  next n =>
    have u := rear_late le_rfl n
    have w := Roll.mem_patch (i := i) (passage.station.symm.subset u) (Itinerary.rear_suffix n)
    exact ((Express.patch (Bonded.valid σ) hi le_rfl ⟨w, hz.2⟩).trans
      (Bonded.overlap σ ⟨⟨n, pad.symm.subset ⟨u, hz.1.2⟩⟩, hz.2.1⟩)).symm

theorem patch (σ) {i j} (ij : i ≤ j) (hj : j ≤ t2.m) :
    EqOn (Y σ i) ((pass σ).row j) (lap i j ×ˢ front) :=
  fun _ h => (early σ (ij.trans hj) ⟨Lap.sub ij hj h.1, h.2⟩).trans
    (Express.patch (Bonded.valid σ) ij hj ⟨h.1.1, h.2⟩)

end

wvariable FarApart GridOK

theorem spans : Spans x :=
  Itinerary.spans (EqOn.mono PortEnvironment.Launch.stepK.pin Bonded.bill.pin)

/-- Whole trajectory from the parking launch; all labels. -/
theorem station (σ) :
    Tour t2 t2.m workspace sparkCore gate₂ (launch σ) (Y σ t2.m) x 0 := by
  let h := ((Bonded.valid σ).row le_rfl).run
  have full : (LaunchDepth.Track.screen t2) t2.m ⊆ Sloop.piece t2.m ∪ rear := by
    rw [pad]
    exact (Itinerary.cover le_rfl).subset
  have e : Forward rear workspace sparkCore (tail σ) x.ambient :=
    ⟨Bonded.tail σ, Bonded.cage σ⟩
  refine Forward.start ?_ (LaunchDepth.Track.open_screen t2 _) h
    (fun _ u => (pad.subset u).1) (parking σ)
  exact Forward.two h.op (LaunchDepth.Track.open_screen t2 _) full
    ((Forward.of_run h).patch h.op h.time .rfl (parking σ) (spans.row le_rfl))
    (e.patch h.op Itinerary.open_rear .rfl (late σ _) (spans.back le_rfl))

wvariable Booth

theorem trim (σ) :
    Tour t2 t2.m front sparkCore gate₂ (launch σ) (Y σ t2.m) x 0 ∧
    EqOn (aura front (Y σ t2.m)) (aura workspace (Y σ t2.m)) (LaunchDepth.Track.screen t2 t2.m) :=
  (station σ).trim (LaunchDepth.Track.ord_screen t2 _) inter_subset_left Booth.front_open Booth.spark
    (Bonded.valid σ).seal.support

/-- On rear, same emission as credited in Bonded. -/
theorem rear_aura (σ i) :
    EqOn (aura front (Y σ i)) (aura workspace (tail σ)) rear :=
  have r := Itinerary.open_rear.isOpen
  have s := rear_late le_rfl
  let a := trim σ
  EqOn.trans (a.1.aura_eqOn s r ((late_station σ i).mono (prod_mono .rfl inter_subset_left)))
    ((a.2.mono s).trans ((station σ).aura_eqOn s r (late σ _).symm).symm)

wvariable Express

/-- Through trajectory on active lanes. -/
theorem journey (σ) : Journey passage front sparkCore gate₂ (launch σ) (Y σ) x 0 where
  holds := (Bonded.valid σ).seal.holds
  wake := spans.wake
  late := Late.zero ..
  tour {i} hi := by
    have h := Express.run (Bonded.valid σ) spans hi
    refine Forward.start ?_ (LaunchDepth.Track.open_screen t2 i) h inter_subset_left (early σ hi)
    refine Forward.two h.op (LaunchDepth.Track.open_screen t2 _) (Itinerary.cover hi).subset
      ((Forward.of_run h).patch h.op h.time .rfl (early σ hi) (fun _ _ => rfl)) ?_
    exact (Forward.of_run (trim σ).1).patch h.op Itinerary.open_rear (rear_late le_rfl)
      ((late_station σ i).mono (prod_mono .rfl inter_subset_left))
      ((spans.back hi).trans (spans.back le_rfl).symm)
  sync := by
    intro i j ij hj q hq
    have s := hq.1.2
    have v : q.1 ∈ (LaunchDepth.Track.screen t2) j := ⟨hq.1.1, Itinerary.route_ok.enter le_rfl hj s⟩
    rcases (Itinerary.cover hj).subset v with h | h
    · obtain ⟨⟨k, a, b⟩, w⟩ := mem_iUnion.mp (Lap.cover hj h)
      exact (patch σ (ij.trans a) b ⟨⟨Roll.OK.next_patch a s w.1, w.2⟩, hq.2⟩).trans
        (patch σ a b ⟨w, hq.2⟩).symm
    · exact (late σ i ⟨h, hq.2.1⟩).trans (late σ j ⟨h, hq.2.1⟩).symm

/-! ### The workspace for K -/

open PortEnvironment
open PortEnvironment.Launch

variable (σ : Angle)

local notation "y" => Y σ nodeV

structure Sight (U : Set 𝓡) (Ω : Set AsymptoticVector3) : Prop where
  track : Forward U Ω sparkCore y (x.shorter t2 nodeV)
  cauchy : ∀ q ∈ U ×ˢ Ω, MovingDomain.curlY y (MovingDomain.dot y) q =
    MovingDomain.frame y q *ᵥ WaveMatch.spin (launch σ) q.2
  glow : EqOn (aura Ω y) (aura front y) U

theorem window : Sight σ (LaunchDepth.Track.screen t2 nodeV) front :=
  let a := (journey σ).tour GridOK.v.lt.le
  ⟨Forward.of_run a, a.cauchy (LaunchDepth.Track.ord_screen t2 _), fun _ _ => rfl⟩

omit [Express] in
theorem room : Sight σ rear workspace := by
  have p := station σ
  have s := rear_late le_rfl
  have o := Itinerary.open_rear
  have e := late_station σ nodeV
  have m := trim σ
  exact {
    track := (Forward.of_run p).patch p.op o s e
      ((spans.back GridOK.v.lt.le).trans (spans.back le_rfl).symm)
    cauchy := fun q h => by
      have a := e.eventuallyEq_of_mem ((o.prod p.op).isOpen.mem_nhds h)
      rw [MovingDomain.curlY_congr a (MovingDomain.eventually_dot a), MovingDomain.frame_congr a]
      exact p.cauchy (LaunchDepth.Track.ord_screen t2 _) _ ⟨s h.1, h.2⟩
    glow := ((p.aura_eqOn s o.isOpen e).trans (m.2.mono s).symm).trans
      (m.1.aura_eqOn s o.isOpen (e.mono (prod_mono .rfl inter_subset_left))).symm
  }

theorem chart {t} (ht : t ∈ K.clock.dom) :
    ∃ U, t ∈ U ∧ Sight σ U (MovingDomain.fibre K.domain t) := by
  by_cases hf : t ∈ Era.full
  · have e : MovingDomain.fibre K.domain t = workspace :=
      ext fun _ => K.dom.trans ⟨fun h => h.2.1, fun h => ⟨ht, h, fun _ => .inl hf⟩⟩
    rw [e]
    exact ⟨rear, Itinerary.full_back ⟨ht.1, hf⟩, room σ⟩
  · have e : MovingDomain.fibre K.domain t = front := ext fun _ => K.dom.trans
      ⟨fun h => ⟨h.2.1, (h.2.2 rfl).resolve_left hf⟩, fun h => ⟨ht, h.1, fun _ => .inr h.2⟩⟩
    rw [e]
    exact ⟨_, ht, window σ⟩

theorem look {q} (h : q ∈ K.domain) {P : Prop}
    (f : ∀ U, Sight σ U (MovingDomain.fibre K.domain q.1) →
      q ∈ U ×ˢ MovingDomain.fibre K.domain q.1 → P) : P :=
  let ⟨_, a, b⟩ := chart σ (K.dom.mp h).1
  f _ b ⟨a, h⟩

theorem spark {q} (h : q ∈ K.domain) (ne : MovingDomain.curlY y (MovingDomain.dot y) q ≠ 0) :
    q.2 ∈ sparkCore :=
  look σ h fun _ s hq => (s.track.euler.inside hq ne).2

theorem cauchy {q} (h : q ∈ K.domain) :
    MovingDomain.curlY y (MovingDomain.dot y) q =
      MovingDomain.frame y q *ᵥ WaveMatch.spin (launch σ) q.2 :=
  look σ h fun _ s hq => s.cauchy q hq

wvariable YardLaws

theorem law : MovingDomain.Euler K.domain K.work y (K.air y x) 0 := by
  have cover : K.domain ⊆ (LaunchDepth.Track.screen t2 nodeV ×ˢ front) ∪ (rear ×ˢ workspace) := by
    intro q h
    obtain ⟨ht, hx, e⟩ := K.dom.mp h
    exact (e rfl).elim (fun r => .inr ⟨Itinerary.full_back ⟨ht.1, r⟩, hx⟩)
      (fun f => .inl ⟨ht, hx, f⟩)
  have a := (window σ).track.euler
  have b := (room σ).track.euler
  exact {
    move := {
      op := K.inlage.op
      reg := (a.move.reg.union b.move.reg a.move.op b.move.op).mono cover
      vol := fun _ h => look σ h fun _ s hq => s.track.euler.move.vol _ hq
      det := fun _ h => look σ h fun _ s hq => s.track.euler.move.det _ hq
      inj := fun t _ hu _ hv => look σ hu fun _ s hq =>
        s.track.euler.move.inj t hq ⟨hq.1, hv⟩
    }
    reg := (a.reg.union b.reg a.move.op b.move.op).mono cover
    inset := K.marker
    inside := fun q h ne => K.wrk.mpr
      ⟨(K.dom.mp h).1,
        yard_mono (by norm_num [edge]) (spark σ h ne).1,
        fun _ => .inr (lantern_core (spark σ h ne).2)⟩
    div := fun _ h => look σ h fun _ s hq => s.track.euler.div _ hq
    velo := fun q h => look σ h fun _ s hq => by
      have z := s.track.euler.velo q hq
      unfold MovingDomain.glow at z
      rw [show (MovingDomain.along y q).1 = q.1 from rfl, MovingDomain.fibre_prod_of_mem hq.1] at z
      exact z
    reg_force := RegularOn.const _
    eqn := fun _ h => look σ h fun _ s hq => s.track.euler.eqn _ hq
  }

theorem awakeCrew : Vanguard where
  law σ := law σ
  size σ _ h := look σ h fun _ s hq => s.track.size _ hq
  cauchy σ _ h := cauchy σ h
  spark σ _ h ne := spark σ h ne
  tangent σ q h :=
    Geo.tangent_of_spin ((law σ).move.vol q h) (cauchy σ h)
      (spin_up _ _)
  self σ _ ht :=
    let ⟨_, a, b⟩ := chart σ ht
    b.glow a

end Voyage

public theorem vanguard_step :
    WStep (Itinerary Bonded FarApart GridOK Booth Express YardLaws) (: Vanguard) := by
  filter_upwards
  intros
  exact Voyage.awakeCrew

/-! ### Billing of deployed through motion and the clearance step -/

namespace Voyage

open Cleared

wvariable Itinerary Bonded FarApart GridOK Booth Express Customs
variable [NearlyInternal.ColKernelTheory] [HarmFrame]

theorem bill :
    emit (deployed light₂ front (Y 0)) = (pass 0).prev + charge front vanguard (light₂ nodeV) := by
  have k := Itinerary.route_ok
  have le := GridOK.v.lt.le
  have j := (journey 0).thru k le
  have a := k.thru le
  have s := j.split a Itinerary.lamp₂
  rw [add_comm]
  exact s.congr fun _ hi =>
    (Customs.coupon (Bonded.valid 0) hi j.holds ((j.cast a).leg hi)).symm

wvariable Calendar BufferedCylinder.Dates

omit [Customs] in
theorem settlement :
    charge front vanguard (light₂ nodeV) =
      (pass 0).next + charge workspace (tail 0) (light₁ 0) := by
  have late_on (t : 𝓡) (ht : t ∈ hours) (e : light₁ 0 t ≠ 0) : t ∈ rear :=
    ⟨ht, Itinerary.lamp₁.path GridOK.timed₁.laws (Nat.zero_le _) e⟩

  have early_on (t : 𝓡) (ht : t ∈ hours) (e : ramp nodeV t ≠ 0) : t ∈ fore nodeV :=
    ((Itinerary.windows PortEnvironment.Launch.K.dial_ok).half GridOK.v.lt.le).active t ht e

  have v := GridOK.v.lt.le
  have j := (journey 0).tour v
  have h := j.aura_eqOn inter_subset_left (Itinerary.open_first _).isOpen (early 0 v).symm
  have a : (pass 0).next = charge front vanguard (ramp nodeV) :=
    charge_congr fun t ht e => h (early_on t ht e)
  have b : charge front vanguard (light₁ 0) = charge workspace (tail 0) (light₁ 0) :=
    charge_congr fun t ht e => rear_aura 0 nodeV (late_on t ht e)
  have p : Visible (SupplementaryPaths.beam front vanguard (ramp nodeV)) :=
    j.visible fun t ht e => (early_on t ht e).1
  have q : Visible (SupplementaryPaths.beam front vanguard (light₁ 0)) :=
    j.visible fun t ht e => rear_late v (late_on t ht e)
  rw [a, ← b]
  unfold charge
  rw [← emit_add p q]
  apply emit_hours
  intro t _
  rw [Pi.add_apply]
  unfold SupplementaryPaths.beam dim
  rw [ramp, Pi.sub_apply, ← add_smul, sub_add_cancel]

theorem clearance : Clearances where
  early := early
  late := late
  patch := patch
  parking := parking
  journey := journey
  parkTour := station
  spans := spans
  bill := bill
  resident := by
    refine ⟨Bonded.cheap, Bonded.pinned,
      (journey 0).visible Itinerary.route_ok Itinerary.lamp₂, ?_⟩
    rw [Repinning.Balanced, bill, settlement, ← add_assoc]
    exact Bonded.bill

end Voyage

public theorem clearances [NearlyInternal.ColKernelTheory] [HarmFrame] :
    WStep (Itinerary Bonded FarApart GridOK Booth Express Customs Calendar BufferedCylinder.Dates)
      (: Clearances) := by
  filter_upwards
  intros
  exact Voyage.clearance

/-!
## Across

Paper III RV, first run. Local legs of the cleared V trajectory
joined through passives.

* Replay local legs on disk estates (the fuller studios). Thus the
  VV hull, and collision matching.
* Take the rotor tour with no terminal bias.
* For the actual motion relabel the original legs (the Sloop pieces,
  and at the station the longer journey). The new legs agree at all
  labels on collars, and throughout the patch on active labels agree
  with the V trajectory.
* Join; thus `Across`.
-/

open LaunchLabels

namespace Turn

wvariable Itinerary Sloop.Almanac Bonded Clearances Booth
wvariable FarApart VV.Harness Warranty Arcade.Replay

-- The pieces to relabel.
def raw (i : ℕ) := if i < t2.m then (pass 0).row i else Y 0 i

open Arcade (Band reserve Replay)

/-- Replaying local legs on disk. -/
structure Tire (i : ℕ) (U : Set 𝓡) (Z : SupplementaryPaths.Motion) : Prop where
  hop : Hop t2 i U Address.disk reserve gate₂ (launch 0) Z
  rolls : VV.Rolls VV.Run.first.P waxX U i (fun _ : Unit => Z)
  eq : EqOn ((pass 0).row i) Z (U ×ˢ workspace)


/-- Buy the fuller disk poses; use their hulls to drive VV.
They'll only be needed to compare on short overlaps. -/
theorem drive :
    ∃ Z : ℕ → SupplementaryPaths.Motion,
      VV.Drive .first waxX (fun i (_ : Unit) => Z i) ∧
      (∀ i, i < t2.m → EqOn (raw i) (Z i) (LaunchDepth.Track.pairBand t2 i ×ˢ workspace)) ∧
      (∀ i, i ≤ t2.m → EqOn (raw i) (Z i) (LaunchDepth.Track.shortBand t2 i ×ˢ workspace)) := by
  have p := Bonded.valid 0
  have k := Itinerary.route_ok
  have tire {i U} (b : Band i U) : ∃ Z, Tire i U Z := by
    obtain ⟨h, g, e⟩ := Replay.all b p
    have a := Replay.roomy b
    exact ⟨_, a.hop g.pose, VV.rolls_two .first a Replay.passive g.kept
      (fun x _ => (p.seal.jet x).norm.trans (by tfast))
      (fun _ => ⟨_, g.pose⟩), e⟩

  -- Choose the leg poses; at the last gate we only need the short band.
  choose! Z good using (fun i (hi : i ≤ t2.m) =>
    tire (i := i) (U := if i <
      t2.m then (LaunchDepth.Track.pairBand t2) i else (LaunchDepth.Track.shortBand t2) i)
      (by split; exact .inr ⟨‹_›, rfl⟩; exact .inl ⟨hi, rfl⟩))
  have leg {i} (h : i < t2.m) : Tire i (LaunchDepth.Track.pairBand t2 i) (Z i) := by
    simpa only [ite_eq_left h] using good i h.le
  have g := good _ le_rfl
  rw [ite_eq_right (lt_irrefl _)] at g

  have d : VV.Drive .first waxX (fun i (_ : Unit) => Z i) := {
    pays := ⟨by tfast, by tfast⟩
    pair _ h := (leg h).rolls
    short := g.rolls
    matched _ h := VV.Harness.matched Warranty.two h fun _ =>
      ⟨_, _, _, Booth.pattern p.seal h, (leg h).hop, k.short_hop h (good _ h).hop⟩
  }

  have lap i (h : i < t2.m) : EqOn (raw i) (Z i) (LaunchDepth.Track.pairBand t2 i ×ˢ workspace) := by
    rw [raw, ite_eq_left h]
    exact (leg h).eq
  refine ⟨Z, d, lap, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | h
  · rw [raw, ite_eq_right (lt_irrefl _)]
    exact ((Clearances.parking 0).mono (prod_mono (Sloop.Almanac.short hi) .rfl)).trans g.eq
  · exact (lap i h).mono
      (prod_mono ((k.short_piece hi).trans (passage.leg h).subset) .rfl)

wvariable GridOK VV.Guide YardLaws

theorem cross : ∃ _ : Rough, Across := by
  have k := Itinerary.route_ok
  have vm : nodeV ≤ t2.m := GridOK.v.lt.le
  have last : raw t2.m = Y 0 t2.m := ite_eq_right (lt_irrefl _)
  have leg {i} (h : i < t2.m) : raw i = (pass 0).row i := ite_eq_left h
  have p := Bonded.valid 0

  -- The rotor itinerary and its induced relabelings.
  obtain ⟨Z, d, pair, short⟩ := drive
  obtain ⟨tour, rides⟩ := VV.Guide.make d VV.Guide.zero
  have ran : VV.Range workspace :=
    ⟨Booth.disk, fun h d => YardLaws.stable h (d.le.trans (by tfast))⟩
  have relabel {i} (a : nodeV ≤ i) (b : i ≤ t2.m) :
      VV.Relabel workspace sparkCore (tour.leg i).send :=
    VV.Harness.relabels (rides.bearing ⟨a, b⟩) (YardLaws.region _) ran
      (Booth.spark.sub.trans inter_subset_right)
  let row i := VV.relabel (tour.leg i).send (raw i)

  -- After relabeling the overlaps match, by the disk ticket.
  have seam : passage.MatchFrom workspace row nodeV := by
    intro i a b t ht v hv
    have va := (relabel a b.le).onto.mapsTo hv
    have vb := (relabel (a.trans (Nat.le_succ _)) b).onto.mapsTo hv
    have ta := k.collar_leg b ht
    have tb := k.collar_short b ht
    exact (pair _ b (x := (t, _)) ⟨ta, va⟩).trans
      ((rides.seam a b t ht () (Booth.disk hv)).trans
        (short _ b (x := (t, _)) ⟨tb, vb⟩).symm)

  -- Stitch.
  let y := passage.join row nodeV
  let g i := gate₂ i ∘ (tour.leg i).send
  have r : Tour t2 nodeV workspace sparkCore g (launch 0) y x 0 := by
    refine k.tour vm Clearances.spans.wake (fun i a b => ?_) seam
    refine (VV.Harness.run (Y := raw i) (g := gate₂ i) (f := 0) ?_ (relabel a b)).1
    rcases b.eq_or_lt with rfl | h
    · rw [passage.station, show passage.k = t2.m from rfl, last]
      exact Clearances.parkTour 0
    have s := (passage.leg h).subset.trans (pair_in_piece h)
    rw [leg h]
    exact (p.row b).run.restrictTime s (passage.open_piece i) (k.start_piece b)
      (fun _ _ => rfl) ((Clearances.spans.row b).mono s) (fun _ _ => rfl)

  -- Check on active lanes: the relabeling drops out.
  have active : EqOn y vanguard (LaunchDepth.Track.screen t2 nodeV ×ˢ front) := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    obtain ⟨i, a, b, w⟩ := k.cover vm ht
    have e := (rides.bearing ⟨a, b⟩).holds (front_soil hv)
    calc
      _ = raw i (t, (tour.leg i).send v) := k.join_patch seam a b ⟨w, hv.1⟩
      _ = raw i (t, v) := congrArg (fun u => raw i (t, u)) e
      _ = Y 0 i (t, v) := by
        rcases b.eq_or_lt with rfl | h
        · exact congrFun last _
        rw [leg h]
        have m := pair_in_piece h ((passage.leg h).subset (Roll.patch_piece w))
        exact (Clearances.patch 0 le_rfl b ⟨(Lap.self b).symm.subset m, hv⟩).symm
      _ = _ := (k.patch_eq (Clearances.journey 0).sync a b ⟨w, hv⟩).symm

  let rough : Rough := ⟨y, tour.leg⟩
  refine ⟨rough, {
    bearing := fun a b => rides.bearing ⟨a, b⟩
    start := rides.start
    terminal := rides.stop
    relay := VV.Guide.relay rides
    range := ran
    active := active
    leg := ?_
    station := ?_
    run := ?_
    glow := ?_
  }⟩
  · intro i a b
    rw [← leg b]
    exact k.join_patch seam a b.le
  · rw [← last]
    exact k.join_patch seam vm le_rfl
  · have e : (tour.leg nodeV).send = VV.shift (tour.bias .first) :=
      congrArg VV.Rotor.send rides.start
    change LaunchedMotion _ _ _ _ (_ ∘ VV.shift (tour.bias .first)) ..
    rw [← e]
    exact r
  · obtain ⟨u, h⟩ := r.trim (LaunchDepth.Track.ord_screen t2 _) inter_subset_left
      Booth.front_open Booth.spark p.seal.support
    exact h.symm.trans (u.aura_eqOn .rfl u.time.isOpen active.symm).symm

end Turn

public theorem across :
    WStep (Itinerary Sloop.Almanac Bonded Clearances GridOK Booth FarApart
      VV.Harness VV.Guide Warranty Arcade.Replay YardLaws)
      (Rough : Across) := by
  filter_upwards
  intros
  exact Turn.cross

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
