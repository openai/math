module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.OnTime
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Swing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gimbal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Season
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forecast
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp

/-!
# Paying for voyages and filling the desks

* At test sessions, represented and approximate costs according to the
  model. Compute through the single-leg program: climate, water,
  gust correction, travel for everyone, landing and emissions.
* All sessions: through qualification and causality. Use the test
  qualifications by ultrafilter.
* Produce actual desks picking up and routing the appropriate signals:
  Dock (arrival), Sail (split, also direct), Issue (alongside Main).
  A `Record` each to tie back to their voyages for dynamical verification.

## Water

The plumes are crew emissions **before** selecting which teams are
visible, and before routing simultaneous legs.

* Plume of sign crew × visibility counts literally in the game.
* Other plumes don't count but remain polynomial, thus after dark
  weighting represent zero.
* For setting up raw wall samples even before the raw voyages, plumes
  from modeled films have representatives clipped in time.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open CascadeTransport.Splash (Toss)
open Analysis.AsymptoticField MemoryGeometry CapsuleExposure CascadeTransport RegularStages Mesh Set
open scoped FastCol Arrow.RawVS

section
variable [Scale] [Params] [Width]

/-- Modeled plume of a single crew. -/
abbrev cloud [Gimbal] [Wet] {l : Leg} {k : Crew} (x : (Load l k).X) :=
  (Splash.cloud (Gimbal.rig l) k).out x

variable [HarmonicTransfer.FarApart] [Gimbal] [Wet] [Express] [Fleet]
  [GimbalLaw] [Wet.Price] [ExpressLaw] [FleetLaw]

private lemma cloud_represents {l k} {x : (Load l k).X} {p w}
    (h : (ride l k).Ok x)
    (hp : Represents p ((steam l).out x.1.1))
    (hw : Represents w ((track l k).out x)) :
    Represents (fun i => (Wet.rawLab l k i (w i), Wet.rawCast l k i (p i) (w i))) (cloud x) :=
  ⟨(Wet.Price.desc _ _).rep hw,
    Wet.Price.represents_cast (Splash.aboard (GimbalLaw.law l) (fare l) k h) hp hw⟩

wvariable Wet.SnapLaw

private lemma cloud_clip {l k} {x : (Load l k).X} (h : (ride l k).Ok x) (a : 𝓡) :
    ∃ p : ∀ i, RawPlume l i, Represents p (a • cloud x) ∧
      (Ev i, ∀ t ∉ Ico 0 1, drip t (p i) = 0) := by
  refine ⟨_, (represents_reprSeq a).smul
    (cloud_represents h (represents_reprSeq _) (represents_reprSeq _)), ?_⟩
  filter_upwards [Wet.SnapLaw.good] with i hi t ht
  rw [map_smul]
  replace ht : t ∉ spin l := fun hm => ht (spin_year _ hm)
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  exact Prod.ext (funext ((hi l k).lab_off _ ht)) ((hi l k).cast_off _ _ ht)

end

theorem tides :
    WStep (HarmonicTransfer.FarApart GimbalLaw ExpressLaw FleetLaw Wet.SnapLaw Wet.Price
           Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
             WakeConstruction.Palette PortObservation.Op Activation.Engine Gates)
      (: StationTides) := by
  filter_upwards
  intros
  constructor
  intro m f h
  obtain ⟨p, hp, hp'⟩ := cloud_clip ((FleetLaw.splash0.ok _).mp h.splash0.ok) f.vis.val
  obtain ⟨q, hq, hq'⟩ := cloud_clip ((FleetLaw.splash1.ok _).mp h.splash1.ok) f.vis.val
  obtain ⟨r, hr, hr'⟩ := cloud_clip ((FleetLaw.splash2.ok _).mp h.splash2.ok) f.vis.val
  refine ⟨fun i => (((p i).1, 0), (((q i).1, 0), (0, (q i).2.1)), ((r i).1, 0), (r i).2.2), ?_, ?_⟩
  · rw [← h.feedback]
    change Represents _ (f.wet0.val.1, f.wet1.val.1, f.wet2.val.1)
    rw [h.receipt0, h.receipt1, h.receipt2]
    exact ⟨⟨hp.1, Represents.zero⟩, ⟨⟨hq.1, Represents.zero⟩, Represents.zero, hq.2.1⟩,
      ⟨hr.1, Represents.zero⟩, hr.2.2⟩
  filter_upwards [hp', hq', hr'] with i p q r
  exact ⟨fun t ht => Prod.ext (congrArg (·.1) (p t ht)) rfl,
    fun t ht => Prod.ext (congrArg (·.1) (q t ht)) rfl,
    fun t ht => Prod.ext rfl (congrArg (·.2.1) (q t ht)),
    fun t ht => Prod.ext (congrArg (·.1) (r t ht)) rfl,
    fun t ht => congrArg (·.2.2) (r t ht)⟩

/-! ## Actualization

One comparison for every leg, at any positive payment covering the input
errors and within the overall budget.
-/

open Budget

section

variable [p : Params] [Scale]

/-- Visibility. As a Col scalar, dark is zero. -/
abbrev light := cpowN (-vp 936)
private def visibility (k : Crew) : 𝓡 := if k = .sign then light else 0

private lemma vis_represents (k) : Represents (fun i => Voyage.vis i k) (visibility k) := by
  unfold Voyage.vis Cargo.weight visibility
  split
  · simpa only [light, scalePower_neg] using! represents_cpowN (-vp 936)
  · simp_rw [dark_eq]
    apply Represents.zero.congr_rapid
    change Rapid (_ - 0)
    rw [sub_zero]
    exact PhysicalCascade.rapid_exp_neg (p.S_pos _)

variable [Width]

abbrev Hold (l : Leg) := Air l ×ₚ In l

def select {l} (k : Group l) (x : (Hold l).X) : (Load l k.1).X :=
  (x.1, Boarding.crew _ k.2 x.2)

private lemma select_lip {l} (k : Group l) (x y : (Hold l).X) :
    ‖select k x - select k y‖ ≤ ‖x - y‖ := by
  change max ‖x.1 - y.1‖ ‖Boarding.crew _ k.2 x.2 - Boarding.crew _ k.2 y.2‖ ≤ _
  rw [← Boarding.crew_sub]
  exact max_le_max le_rfl (Boarding.norm_le_iff.mp le_rfl _ _)

variable [Express] [Fleet]

def haul : (l : Leg) → Hold l ⇝ Out l
  | .arrive => Fleet.a.sideQ
  | .sail => ship1
  | .toMain => shipM
  | .issue => ship2

private lemma haul_crew {l} (x : (Hold l).X) : ∀ k h,
    Boarding.crew k h ((haul l).out x) = (ride l k).out (select ⟨k, h⟩ x) := by
  cases l
  all_goals first | rw [Boarding.forall_late] | rw [Boarding.forall_early]
  all_goals repeat' constructor

section
variable [ExpressLaw] [FleetLaw]

private lemma haul_dispatch (l) : Dispatch (method l) (haul l) := by
  cases l
  · exact FleetLaw.a.sideQ
  · exact dispatchM
  · exact dispatch1
  · exact dispatch2

private lemma select_ok {l} (k : Group l) {x : (Hold l).X} (h : (haul l).Ok x) :
    (ride l k.1).Ok (select k x) :=
  let h := ((haul_dispatch l).ok _).mp h
  ((fare l).ok _ _).mpr ⟨h.1, Boarding.norm_le_iff.mp h.2 _ _⟩

end

variable [Wet] [Gimbal]

def haze (l) (x : (Hold l).X) : (Toss l).X :=
  if h : rides l .sign then light • cloud (select ⟨.sign, h⟩ x) else 0

omit [Express] [Fleet] in
private lemma haze_sum (l) (x : (Hold l).X) :
    haze l x = ∑ k : Group l, visibility k.1 • cloud (select k x) := by
  unfold haze
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem ⟨.sign, h⟩ (Finset.mem_univ _)]
    · rfl
    · intro k _ hk
      rw [visibility, ite_eq_right (fun e => hk (Subtype.ext e)), zero_smul]
  next h =>
    refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨k, hk⟩ _
    have ne : k ≠ .sign := by rintro rfl; contradiction
    rw [visibility, ite_eq_right ne, zero_smul]

variable [Wet.Price] [GimbalLaw] [HarmonicTransfer.FarApart] [ExpressLaw] [FleetLaw]

private lemma haze_fee {l} {x y : (Hold l).X} (h : (haul l).Ok x)
    {r} (hy : ‖y - x‖ ≤ r) (hr : r ≤ (fee 951.6)⁻¹) :
    ‖haze l y - haze l x‖ ≤ r / fee 935 := by
  unfold haze
  split
  next hs =>
    let k : Group l := ⟨.sign, hs⟩
    have d := (select_lip k y x).trans hy
    have ok := (Splash.ok (GimbalLaw.law l) (fare l) _ _).mpr (select_ok k h)
    have lip := (Splash.reg (GimbalLaw.law l) _).lip ok
      (d.trans (hr.trans (by trop)))
    rw [← smul_sub]
    refine (norm_smul_le ..).trans ((mul_le_mul_of_nonneg_left lip (norm_nonneg _)).trans ?_)
    rw [← mul_assoc, div_eq_inv_mul]
    exact mul_le_mul (by trop) d (norm_nonneg _) (by trop)
  · rw [sub_self, norm_zero]
    exact div_nonneg ((norm_nonneg _).trans hy) (Real.exp_pos _).le

variable [Roster] [PacketTravel.Direct] [PacketTravel.Reservation]

private lemma voyage_represents {l} (v : ∀ i, Voyage l i) {x : (Hold l).X} (h : (haul l).Ok x)
    (hx : Represents (fun i => ((v i).air, (v i).cargo)) x) :
    Represents (fun i => (v i).lands) ((haul l).out x) ∧
      Represents (fun i => (v i).spray) (haze l x) := by
  have hgate := (((haul_dispatch l).ok _).mp h).1
  have hsel (k : Group l) : Represents (fun i => ((v i).air, (v i).parcel k)) (select k x) :=
    ⟨hx.1, Boarding.represents_iff.mp hx.2 k.1 k.2⟩
  constructor
  · refine Boarding.represents_iff.mpr fun k r => ?_
    simp_rw [haul_crew]
    conv =>
      arg 1; ext i
      rw [(v i).lands_crew ⟨k, r⟩]
    exact (GimbalLaw.law l).ride_represents r (hsel ⟨k, r⟩) hgate
  · have hcloud (k : Group l) : Represents (fun i => (v i).plume k) (cloud (select k x)) := by
      have hs : Represents (fun i => (v i).steam) ((steam l).out x.1.1) :=
        (forecast_represents (l := l) hx.1.1).1
      have ht : Represents (fun i => (v i).tracks k) ((track l k.1).out (select k x)) := by
        simp_rw [Voyage.tracks_eq]
        exact (GimbalLaw.law l).track_represents k.2 (hsel k) hgate
      exact cloud_represents (select_ok k h) hs ht
    rw [haze_sum]
    unfold Voyage.spray
    -- Give the summand explicitly (avoids costly unification).
    exact Represents.sum (F := (Toss l).raw)
      (x := fun (k : Group l) i => Voyage.vis i k.1 • (v i).plume k)
      (fun k => (vis_represents k.1).smul (hcloud k)) _

variable {l : Leg}

/-- Input warranty for model comparison, at allowance `r`. -/
structure Tender (v : ∀ i, Voyage l i) (r : ℝ) (y : (Out l).X)
    (z : (Toss l).X) (x : (Hold l).X) : Prop where
  call : ControllerOperation.Call (haul l) x y
  climate : Approximates (Climate l) r (fun i => (v i).climate) x.1.1
  water : Approximates (Water _) r (fun i => (v i).water) x.1.2
  cargo : Approximates (In l) r (fun i => (v i).cargo) x.2
  target : z = haze l x

/-- Actualization through the voyage. -/
structure Invoiced (v : ∀ i, Voyage l i) (r : ℝ) (y : (Out l).X) (z : (Toss l).X) : Prop where
  lands : Approximates (Out l) (r * fee 930) (fun i => (v i).lands) y
  plume : Approximates (Toss l) (r / fee 935) (fun i => (v i).spray) z
  ready : Ev i, (v i).Ready

private lemma Tender.charge [Crossing] {v r y z x} (h : Tender (l := l) v r y z x)
    (upper : r ≤ (fee 951.6)⁻¹)
    (airborne : Ev i, (v i).Airborne (v i).addend)
    (cost : Approximates (Near _) r (fun i => (v i).addend) 0) :
    Invoiced v r y z := by
  rw [h.target]
  have n := h.water.fst.add cost
  rw [add_zero] at n
  have rep : Approximates (Hold l) r (fun i => ((v i).air, (v i).cargo)) x :=
    (h.climate.prod (n.prod h.water.snd)).prod h.cargo
  obtain ⟨z, hz, dist⟩ := rep
  have a : ‖z - x‖ ≤ (fee 929.35)⁻¹ := dist.trans (upper.trans (by trop))
  have d := haul_dispatch l
  have ok := d.reg.safe h.call.1 a
  obtain ⟨r₁, r₂⟩ := voyage_represents v ok hz
  constructor
  · refine ⟨_, r₁, ?_⟩
    rw [← h.call.2, mul_comm]
    exact (d.reg.lip h.call.1 a).trans
      (mul_le_mul (by trop) dist (norm_nonneg _) (Real.exp_pos _).le)
  · exact ⟨_, r₂, haze_fee h.call.1 dist upper⟩
  · obtain ⟨gate, cap⟩ := (d.ok _).mp ok
    have hb : Ev i, ‖(v i).cargo‖ < PhysicalCascade.high 929.35 i :=
      hz.snd.eventually_lt (cap.trans_lt (by trop))
    filter_upwards [airborne, hb, Crossing.tickets gate hz.fst] with i air hb tic
    refine ⟨air, tic, fun j => ?_⟩
    exact (norm_le_pi_norm ((Boarding.ship _ _ _).symm (v i).cargo) j).trans
      (by rw [LinearIsometryEquiv.norm_map]; exact hb.le)

variable [SlotSession] [PoseLine] [Command] [Calendar] [FrameRegistration.Score]

structure Paid (v : ∀ i, Session i → Voyage l i) (d : Desk)
    (y : Test → (Out l).X) (z : Test → (Toss l).X) : Prop where
  receipt (s : Test) :
    Invoiced (fun i => v i (s i)) (pay d s) (y s) (z s)
  timely : Ev i, OnTime (v i)

/-- General criterion for paying a voyage, on model tests **and** causally. -/
class Steers : Prop where
  charge {l : Leg} {v : ∀ i, Session i → Voyage l i} {d y z}
    (pose : ∀ i s, (v i s).pose = PoseLine.bundle s)
    (gust : ∀ i s, (v i s).gust = Mesh.gust s)
    (early : Ev i, Enter (v i))
    (tender : ∀ s : Test, ∃ x, Tender (fun i => v i (s i)) (pay d s) (y s) (z s) x) :
    Paid v d y z

end

theorem permit :
    WStep (HarmonicTransfer.FarApart ExpressLaw FleetLaw GimbalLaw Crossing Wet.Price PoseLine.Charged
           Cabled Mesh.Funded PacketTravel.PodLaw
             PacketTravel.DirectOk PacketTravel.Secure Roster.Sound
           Pinpoint.Paid Wet.SnapLaw)
      (: Steers) := by
  filter_upwards
  intros
  constructor
  intro l v d y z pose gust early tender
  have h (s : Test) : Invoiced (fun i => v i (s i)) (pay d s) (y s) (z s) := by
    obtain ⟨x, hx⟩ := tender s
    obtain ⟨a, b⟩ := gust_price s (fun i => v i (s i)) d (fun i => pose ..) (fun i => gust ..)
    exact hx.charge (Mesh.Funded.upper ..) a b
  refine ⟨h, ?_⟩
  have ready : Ev i, ∀ s, (v i s).Ready := holds_all_dep.mpr fun s => (h s).ready
  filter_upwards [sailing (eventually_funded.mono fun _ _ => thin), early, ready] with i ok e g
  exact ok l (v i) (pose i) (gust i) e g

/-! ## The three actual desks

Trips and the raw wires they compute. Per session, using only available
inputs (held wall inputs through life; cargo and proxy from preceding
stages).
-/

section

open PacketTravel

variable [Scale] [Params] [Width] [Calendar] [FrameRegistration.Score]

variable [SlotSession] [Intake] [PoseLine] [Command]
variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet]
variable {i : ℕ}

namespace Dock

def voyage (s : Session i) : Voyage .arrive i :=
  ⟨PoseLine.bundle s, 0, Intake.water0 s, Intake.packet s, gust s⟩

abbrev desk : Arrival where
  cargo s := (voyage s).lands
  water0 s := ((voyage s).near, 0)
  proxy s := (voyage s).fax

class Record [a : Arrival] : Prop where
  desk : a = Dock.desk
  timely : Ev i, OnTime (i := i) voyage

end Dock

namespace Sail

variable [Departure]

def side (s : Session i) : Voyage .sail i :=
  ⟨PoseLine.bundle s, 0, Intake.water1 s, Departure.side s, gust s⟩

def direct (s : Session i) : Voyage .toMain i :=
  ⟨PoseLine.bundle s, 0, Intake.waterM s, Departure.direct s, gust s⟩

abbrev desk : Midpoint where
  pass s := (side s).lands
  cargo s := (direct s).lands
  water1 s := ((side s).near, (direct s).fax)
  waterM s := ((direct s).near, (side s).fax)
  proxy s := (side s).fax + (direct s).fax

class Record [d : Midpoint] : Prop where
  desk : d = Sail.desk
  timely : Ev i, OnTime (i := i) side ∧ OnTime (i := i) direct

end Sail

namespace Issue

variable [Midpoint] [Lighthouse]

def voyage (s : Session i) : Voyage .issue i :=
  ⟨PoseLine.bundle s, Lighthouse.proxy s, Intake.water2 s, Midpoint.pass s, gust s⟩

abbrev desk : Post where
  packet s := (voyage s).lands
  water2 s := ((voyage s).near, 0)
  wall s := (voyage s).wall
  proxy s := (voyage s).fax

class Record [d : Post] : Prop where
  desk : d = Issue.desk
  timely : Ev i, OnTime (i := i) voyage

end Issue

end

section
variable [p : Params] [SlotSession]

private lemma pay_public [Mesh.Funded] (d s) :
    pay d s / fee 935 ≤ pay d s * fee 930 :=
  (div_le_self (Mesh.Funded.pos ..).le (one_le_fee _)).trans
    (le_mul_of_one_le_right (Mesh.Funded.pos ..).le (one_le_fee _))

private lemma pay_zero [Scale] [Mesh.Funded] {A : VS} (d s)
    [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)] [ModelNorm A.X A.raw] :
    Approximates A (pay d s / fee 935) (fun _ => 0) 0 :=
  .of_represents .zero (div_nonneg (Mesh.Funded.pos ..).le (Real.exp_pos _).le)

end

/-! Same recipe for each desk:

* Invoice voyage(s) via `Steers`, using intake and prior deliveries for
  tender (for every sequence of sessions), and for prefix warranties.
* Route cargo, water and broadcasts; write receipts with the requested
  precision. On Sail the water includes the fax from the opposite leg;
  the external fax is the sum. One leg counts dark in model.
* Issue the causality and oscillation outputs for that desk, and
  retain records for slot physics.
-/

theorem dock :
    WStep (Steers GimbalLaw ControllerOperation.Rider Mesh.Funded
      Vouched Intake.Fare Intake.Charged PoseLine.Fare)
      (Arrival Arrival.Fare Arrival.Charged : Dock.Record) := open Dock in by
  filter_upwards
  intros
  have charge :
      Paid (fun _ => voyage) .arrive (fun s => (model s).land)
        (fun s => (model s).film.w0.val) := by
    refine Steers.charge (fun _ _ => rfl) (fun _ _ => rfl) ?_ fun s => ?_
    · filter_upwards with i
      exact ⟨Intake.Charged.water0 i, fun p _ => Intake.Charged.packet p, fun _ _ _ _ => rfl⟩
    · have ok := ControllerOperation.Rider.response (Vouched.small s)
      refine ⟨_, ok.arrive, .of_represents (PoseLine.Fare.bundle s).2.1.2 (Mesh.Funded.pos ..).le,
        Intake.Fare.water0 s, .of_represents (Intake.Fare.packet s) (Mesh.Funded.pos ..).le, ?_⟩
      exact congrArg (· • _) ok.vis
  let a := desk
  have wet (s) : Approximates Splash0 (pay .arrive s / fee 935)
      (fun i => (a.water0 (s i), a.proxy (s i))) (model s).film.wet0.val := by
    rw [(ControllerOperation.Rider.response (Vouched.small s)).valid.receipt0]
    have w := (charge.receipt s).plume
    exact (w.fst.prod (pay_zero ..)).prod w.snd.fst
  refine ⟨a, ⟨fun s => (charge.receipt s).lands,
    fun s => (wet s).fst, fun s => (wet s).snd.mono (pay_public ..)⟩,
    ⟨?_⟩, rfl, charge.timely⟩
  filter_upwards [charge.timely] with i h
  exact ⟨fun p e => h.delivered p (time02.le.trans e), h.near.prod fresh_zero⟩

theorem depart :
    WStep (Steers GimbalLaw ControllerOperation.Rider Mesh.Funded
      Vouched Intake.Fare Intake.Charged PoseLine.Fare
           Departure.Fare Departure.Charged)
      (Midpoint Midpoint.Fare Midpoint.Charged : Sail.Record) := open Sail in by
  filter_upwards
  intros
  have charge :
      Paid (fun _ => side) .sail (fun s => (model s).pass)
        (fun s => (model s).film.w1.val) := by
    refine Steers.charge (fun _ _ => rfl) (fun _ _ => rfl) ?_ fun s => ?_
    · filter_upwards [Departure.Charged.good] with i dep
      exact ⟨Intake.Charged.water1 i, dep.side, fun _ _ _ _ => rfl⟩
    · have ok := ControllerOperation.Rider.response (Vouched.small s)
      refine ⟨_, ok.sail, .of_represents (PoseLine.Fare.bundle s).2.2.1 (Mesh.Funded.pos ..).le,
        Intake.Fare.water1 s, (Departure.Fare.side s).mono (Mesh.Funded.sail s), ?_⟩
      exact congrArg (· • _) ok.vis
  have other :
      Paid (fun _ => direct) .sail (fun s => (model s).land2) (fun _ => 0) := by
    refine Steers.charge (fun _ _ => rfl) (fun _ _ => rfl) ?_ fun s => ?_
    · filter_upwards [Departure.Charged.good] with i dep
      exact ⟨Intake.Charged.waterM i, dep.direct, fun _ _ _ _ => rfl⟩
    · exact ⟨_, (ControllerOperation.Rider.response (Vouched.small s)).thru,
        .of_represents (PoseLine.Fare.bundle s).2.2.1 (Mesh.Funded.pos ..).le,
        Intake.Fare.waterM s, (Departure.Fare.direct s).mono (Mesh.Funded.sail s), rfl⟩
  let a := desk
  have wet (s) : Approximates Splash1 (pay .sail s / fee 935)
      (fun i => ((a.water1 (s i), a.waterM (s i)), a.proxy (s i))) (model s).film.wet1.val := by
    rw [(ControllerOperation.Rider.response (Vouched.small s)).valid.receipt1]
    have w := (charge.receipt s).plume
    have z := (other.receipt s).plume
    refine ((w.fst.prod z.snd.fst).prod (z.fst.prod w.snd.fst)).prod ?_
    rw [← add_zero ((model s).film.w1.r.l).1]
    exact w.snd.fst.add z.snd.fst
  refine ⟨a, ⟨fun s => (charge.receipt s).lands, fun s => (other.receipt s).lands,
    fun s => (wet s).fst.fst, fun s => (wet s).fst.snd, fun s => (wet s).snd.mono (pay_public ..)⟩,
    ⟨?_⟩, rfl, charge.timely.and other.timely⟩
  filter_upwards [charge.timely, other.timely] with i h k
  exact ⟨fun p e => h.delivered p (time13.le.trans e),
    fun p e => k.delivered p (time13.le.trans e), h.near.prod k.fax, k.near.prod h.fax⟩

theorem land :
    WStep (Steers GimbalLaw ControllerOperation.Rider Mesh.Funded
      Vouched Intake.Fare Intake.Charged PoseLine.Fare
           Midpoint.Fare Midpoint.Charged Lighthouse.Fare Lighthouse.Charged)
      (Post Post.Fare Post.Charged : Issue.Record) := open Issue in by
  filter_upwards
  intros
  have charge :
      Paid (fun _ => voyage) .issue (fun s => (model s).issue)
        (fun s => (model s).film.w2.val) := by
    refine Steers.charge (fun _ _ => rfl) (fun _ _ => rfl) ?_ fun s => ?_
    · filter_upwards [Midpoint.Charged.good, Lighthouse.Charged.good] with i mid main
      exact ⟨Intake.Charged.water2 i, fun p e => mid.pass p (time13.ge.trans e),
        fun p _ ht => main.proxy p _ ⟨time13.ge.trans ht.1, ht.2⟩⟩
    · have ok := ControllerOperation.Rider.response (Vouched.small s)
      have g (d) : pay d s ≤ pay d s * fee 930 :=
        le_mul_of_one_le_right (Mesh.Funded.pos ..).le (one_le_fee _)
      have up := (Mesh.Funded.main s).trans ((g .main).trans (Mesh.Funded.issue s))
      refine ⟨_, ok.issue,
        .prod (.of_represents (PoseLine.Fare.bundle s).2.2.2 (Mesh.Funded.pos ..).le)
          ((Lighthouse.Fare.proxy s).mono (Mesh.Funded.issue s)),
        (Intake.Fare.water2 s).mono ((g _).trans up), (Midpoint.Fare.pass s).mono up, ?_⟩
      exact congrArg (· • _) ok.vis
  let a := desk
  have wet (s) : Approximates Splash2 (pay .issue s / fee 935)
      (fun i => ((a.water2 (s i), a.wall (s i)), a.proxy (s i))) (model s).film.wet2.val := by
    rw [(ControllerOperation.Rider.response (Vouched.small s)).valid.receipt2]
    have w := (charge.receipt s).plume
    exact ((w.fst.prod (pay_zero ..)).prod w.snd.snd).prod w.snd.fst
  refine ⟨a, ⟨fun s => (charge.receipt s).lands,
    fun s => (wet s).fst.fst, fun s => (wet s).fst.snd, fun s => (wet s).snd.mono (pay_public ..)⟩,
    ⟨?_⟩, rfl, charge.timely⟩
  filter_upwards [charge.timely] with i h
  exact ⟨h.delivered, h.near.prod fresh_zero, h.wall⟩

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
