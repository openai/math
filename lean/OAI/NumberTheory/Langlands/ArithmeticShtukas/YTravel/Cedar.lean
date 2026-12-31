module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Trip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Terrain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.RainIntegralPatter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Objective
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Loyal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark

/-!
# Trip claim valuation

Signature used by Windrow. `r := stop.trip valid.toOk` for
a valid mixer and its auxiliary stop. Then `r.big` is the front
(Y slot), `r.lot` the lot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Aero Supply Emission Pair
open ArithmeticIntersections Arith Couture
open Solo Moray Wall Clearance Exchange.Glacier
open scoped Flume Shuttles

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  [HaveLocale] [Flume] [Shuttles] [∀ R : Wall.Roster, Wall.WTProgram R]
  {W : Hanger g} [g.ValidBig]

abbrev Trip.pledge (r : Trip W) {B : Basic F g.n g.b} (e : Spiral g W.P W.T B)
    (z : (r.p.orbit e.galaxy).V) (v : g.setup.FanMap) : ℂ :=
  -(↑√r.finish.vol : ℂ)⁻¹ * ((g.clock.totalDim / 2).factorial : ℂ)⁻¹ *
    ((g.d.mosaic g.hn).selfScalar * (r.p.orbit e.galaxy).row z) * v.sample B.Φ

variable (W)

def Travels (D : Daylight g.setup) (R : Reservoir) (c : Census) : Prop :=
  ∀ (p : Townhall W.toAgora c) B (e : Spiral g W.P W.T B) o,
  (e.estate W p).NearAccounts o →
  ∀ r : Trip W,
  W.Rgov.Crosswind W.street.D (W.bg.fuel g.setup) r.v →
  r.p.Full e.galaxy r.v →
  ∀ i j, Windrose.Trial W.Rgov r.v r.n r.big r.lot i j →
  ∀ s : Shelf g r.finish.l, s.Prepared R →
  ∀ K, Cove (g.arcRise r.finish.l) K r.finish.t r.b r.n →
  ∀ a, 0 < a → a < s.pantry.rate D K →
  ∀ u z v, ∃ t, r.finish.Punch D R s.pantry K r.b r.n v t ∧
    Loyal (W.rseat.lights t _) mainU r.b a i.data .direct
      (Illum.Objective.bare (W.Rgov.years _) mainU r.b i.data .direct).root
      (g.clock.totalDim / 2)
      (o.wide r.v u (r.big.palette mainU) (r.lot.palette mainU) i j r.p.d r.p.good z)
      (r.pledge e z v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
