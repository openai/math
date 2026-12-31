module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Earnings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Clear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Sill

/-!
# Alerts from the final years
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]
variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

open Iris Clearance Latitude
variable [TravelKit]
variable {D : Daylight S} {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H} {d : Dealer S}
  {e : Episode l a V} {g : Tune l a}
  {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}

open Episode

/-- Canonical houses at actual years. -/
abbrev Episode.houses (e : Episode l a V) (u : Hut s o l) (g : Tune l a)
    (X : g.pair.fx → ℚ) (r : e.Streets u) (k : Knapsack) (i : J) :=
  (k.X.years ((e.crew u r).pull ((diagonal V).piece i))).sifted frame g.pair.fx
    (e.bill u i) (u.plate.win.slits (e.W i) frame) (g.pair.fx.extend X)

namespace Applause

variable (app : Applause D u sx d) (air : e.OnAir D g) (red : g.Red V e.T e.t X Y)
  {r : e.Streets u} {bid : Bid}
include app air red

lemma row_alert (contract : Contract d o.p g.D bid) (k : Knapsack) (sound : k.Sound) :
    ∀ᶠ i in V.f,
      (g.player X Y).Alert ((e.crew u r).pull ((diagonal V).piece i))
        frame (e.bill u i) (e.order D sx g r i) g.D bid k (e.houses u g X r k i) := by
  filter_upwards [app.earned air red] with i hi
  obtain ⟨b,_,q⟩ := hi
  rw [b.order sx]
  exact (q (b.streets sx r)).alert bid k contract sound

variable {R₀ : Theme I} {U : UFrame I} {c : Crew B.N.op R₀} {m : R₀.Records}
  {voy : Voyage c U m (e.crew u r) (diagonal V) (e.headliner u)}
  {z : Bids (Worth.Mask S) c U m}

lemma alert (ride : (g.player X Y).Ride S voy z (e.order D sx g r))
    (contract : Contract d o.p g.D bid) (k : Knapsack) (sound : k.Sound)
    {home}
    (parked : Parked (k.X.crowd (e.crew u r) (diagonal V) g.pair.fx (e.headliner u)).bup
      (voy.arr g.pair.fx k.X) home (e.houses u g X r k)) :
    (g.player X Y).Alert c U m z g.D bid k home :=
  letI := air.ci
  ride.alert sound parked (app.row_alert air red contract k sound)

lemma smoke (ride : (g.player X Y).Ride S voy z (e.order D sx g r))
    (contract : Contract d o.p g.D bid) :
    (g.player X Y).Smoke c U m z g.D bid := by
  intro k sound
  refine app.alert air red ride contract k sound ?_
  intro a v hv
  obtain ⟨w,e,h⟩ := ride.lodgeX _ sound.x a v hv
  refine ⟨w,e,h.mono ?_⟩
  rintro i ⟨p,hp,f⟩
  exact ⟨p, Beam.home_sifted (app.motor air red).ready.x _ _ hp, f⟩

end Applause

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
