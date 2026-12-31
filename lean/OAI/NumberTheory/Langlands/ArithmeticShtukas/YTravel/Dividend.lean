module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Trip.Copse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Cedar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RainIntegralSpindle

/-!
# Hearing the claim at departure

Compute the root gap for the big claim via a plaque mean for the small
salary at the initial turn vector.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Aero Supply Emission Pair
open ArithmeticIntersections Arith Couture
open Solo Moray Wall Clearance Oriel XP PIT
open scoped Flume Shuttles MotionKit

private lemma balance (d : ℕ) (w : ℝ) (y s x : ℂ) :
    (↑(w⁻¹) : ℂ) * (-(y ^ d / d.factorial) * (s * x)) =
      y ^ d * (-(w : ℂ)⁻¹ * (d.factorial : ℂ)⁻¹ * s * x) := by
  push_cast
  ring

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  [HaveLocale] [Flume] [Shuttles] [∀ R : Wall.Roster, Wall.WTProgram R]
  [g.ValidBig]
  {W : Hanger g} {D : Daylight g.setup} {R : Reservoir} {c : Census}

/-- Appointment law hypotheses at a common date. -/
structure Picnic (W : Hanger g) (D : Daylight g.setup) (R : Reservoir) (c : Census) : Prop where
  sun : W.street.Sunny
  glass : Glazed W c
  weather : Weather W.tree D R
  lit (d hd) : ∃ s : Shelf g (W.scope d hd),
    s.Prepared R ∧ s.salon.flare.Festival R
  port : Port W.toPalace D R c
  nectar (P : Pulp W.toPalace) : Nectar.Endowment g P D R c
  serves (p : Townhall W.toAgora c) (d hd) :
    (p.slot d hd).Serves (c.emblem (W.scope d hd))
  hired (p : Townhall W.toAgora c) (d hd) : (p.sash d hd).Hired c
  enamel (_ : Townhall W.toAgora c) (d hd) :
    ∃ B : ((W.scope d hd).twilight ((W.scope d hd).moon c.min)).Tables, B.Enamel c
  panel (r : Trip W) : r.start.CoversPanel r.a

namespace Trip

variable (kit : Picnic W D R c)
    {r : Trip W} {p : Townhall W.toAgora c}
    {s : Shelf g r.start.l} {i : W.Rgov.Pad mainU}

include kit in
lemma raw_gap (p : Townhall W.toAgora c) (salary : r.Salaried i)
    (ready : s.Prepared R) (lit : s.salon.flare.Festival R)
    (buys : r.start.Buys D R s.pantry r.early r.a r.n) {v t}
    (punch : r.start.Punch D R s.pantry r.early r.a r.n v t)
    (u α) {y} (pos : 0 ≤ y) :
    glint (R := W.Rgov) .direct (W.rseat.lights t _) r.a i y (r.gross p u i α) =
      -((y : ℂ) ^ (g.clock.totalDim / 2) / (g.clock.totalDim / 2).factorial) *
        Nectar.hearing g r.start.l v α := by
  obtain ⟨_,lo,hi⟩ := exists_between (s.pantry.rate_pos D r.early)
  obtain ⟨_,tab⟩ := kit.enamel p r.p.d r.p.good
  have farm := (kit.nectar _).harvest (r.start_viable (forecast kit.sun)) le_rfl r.early_cove
    (kit.panel r) s.salon s.k rfl ready.stock lit ⟨lo,hi⟩ tab
    (kit.hired p r.p.d r.p.good) (p.warranty r.p.d r.p.good) (p.slot r.p.d r.p.good)
    (kit.serves p r.p.d r.p.good)
    (Hanger.meter_far mainU (fun _ => u)) (i := i) salary.apt .direct
  let root := (Illum.Objective.bare (r.start.seat.years _) mainU r.a i.data .direct).root
  exact farm.gap punch True.intro buys (w := root)
    (ordinary_of_rankOne _ (.of_forall fun _ => Bench.rank_unit _)) pos α

include kit in
lemma paycheck [MotionKit] [Rain.CRC]
    {B : Basic F g.n g.b} {e : Spiral g W.P W.T B} {o : (e.estate W p).Payroll}
    (near : (e.estate W p).NearAccounts o) (full : r.p.Full e.galaxy r.v)
    (salary : r.Salaried i)
    (ready : s.Prepared R) (lit : s.salon.flare.Festival R)
    (buys : r.start.Buys D R s.pantry r.early r.a r.n) {v t}
    (punch : r.start.Punch D R s.pantry r.early r.a r.n v t)
    (u z) {y} (pos : 0 ≤ y) :
    glint (R := W.Rgov) .direct (W.rseat.lights t _) r.a i y (r.pay o u i z) =
      (y : ℂ) ^ (g.clock.totalDim / 2) * r.pledge e z v := by
  have hear : Nectar.hearing g r.start.l v (r.ticket e z) =
      (g.rainFactor * (r.p.orbit e.galaxy).row z) * v.sample B.Φ :=
    g.spindle r.start.l _ (e.success r.p.d r.p.good) z _ v
  rw [rate kit.sun kit.glass near full salary, ← Complex.coe_smul, map_smul,
    raw_gap kit p salary ready lit buys punch _ _ pos, hear]
  exact balance ..

end Trip

variable [Rain.CRC] [MotionKit] [Dust.ChartKit]
    [WhAPI] [BureauAPI] [TileAPI] [RootAPI]
    [W.toPalace.Installed] [Desk W.toPalace] [Gusts W.toPalace]

theorem travels (kit : Picnic W D R c) : Travels W D R c := by
  intro p B e o near r wind full i j trial t stocked K cove a lo hi u z v
  obtain ⟨_,salary⟩ := r.exists_salaried (forecast kit.sun)
  obtain ⟨s,ready,lit⟩ := kit.lit r.p.d r.p.good
  obtain ⟨buys,sale⟩ := Trip.sales (r := r) (s := s) kit.weather ready stocked cove
  obtain ⟨_,start,small,big⟩ := sale v
  refine ⟨_,big,r.bridge (forecast kit.sun) wind near.fair salary trial kit.port
    small big ⟨lo,hi⟩ ?_⟩
  exact fun _ pos => Trip.paycheck kit near full salary ready lit buys start u z pos.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
