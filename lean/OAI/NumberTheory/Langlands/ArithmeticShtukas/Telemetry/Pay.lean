module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Market
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Burn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Accepted.Passage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Waybill
import OAI.NumberTheory.Langlands.LatticeModifications.SummerMeter

/-!
# Market day
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

private lemma day_dim_pos {F : Type} [Field F] [NumberField F] (g : Config F) :
    0 < g.clock.totalDim := by
  let k : g.clock.Panel := .inl (.inr (g.pos 0))
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨k, Finset.mem_univ _, Nat.sub_pos_of_lt g.hn⟩

variable [TravelKit] [BurnLaw]

section

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {α : Preamble W}

private lemma pay {e : Ephemeris α} {D : Daylight g.setup} {dealer}
    (h : e.Accepted D) (warm : e.Warm dealer) : e.Market := by
  intro I J U V L p r valid d A B z x y wages
  have ok : α.meter.OK := α.ordered.meter (day_dim_pos g)
  have rows := Eventually.of_forall (f := U.f)
    (fun i => (warm.r (p.row 0 i) d).afloat)
  have ride := (h.passage p valid d α.meter ok rows).2
  exact ride.waybill rows
    (.of_forall fun i => (h.rooted.ready (p.row 0 i) d).right)
    ok rfl (α.card.le_summerGrid_g (S := g.setup) α.D) rfl
    (fun _ s => s.1)
    (.of_forall wages)

end

public lemma MarketLaw.of : MarketLaw where
  market := pay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
