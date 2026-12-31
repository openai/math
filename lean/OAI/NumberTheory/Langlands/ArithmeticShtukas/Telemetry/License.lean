module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Sponsors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cool
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Radio
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit

/-!
# Audibility at the ephemeris
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission Mountain Lite Probe

lemma cool_fare (α : Preamble W) (E : Estate W.street)
    (cool : Cool W.street.Q E.a) :
    UniformFare (D := W.street) (o := .direct) E α.b := by
  obtain ⟨M, _, earn⟩ := cool (fun p => Service.spark_lights p α.short α.b.sub_union)
  have h : 𝓝 α.b.colors ≤ Service.nearLights (g := g) α.b.union α.b.colors :=
    tendsto_iff_comap.mp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp tendsto_id i.val)
  exact ⟨M, fun _ => (earn _ _).filter_mono h⟩

open scoped Flume Shuttles
variable [HaveLocale] [Flume] [Shuttles]
  [∀ R : Wall.Roster, Wall.WTProgram R]
variable [W.B.Valid] [W.T.Valid] [WinningPolicy W.T.K] [HasDonors g W.T.K]
  [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [Lab.BookLaw]
  [MintLaw] [DG.RoofLaw] [DG.Db.Law] [PricingAPI]
  [MarketLaw] [RevivalLaw] [RevueLaw]
variable {α : Preamble W} {e : Ephemeris α} {L : Daylight g.setup} {d : Iris.Dealer g.setup}
  {C : Census} {p : Townhall W.toAgora C}
  {B : Basic F g.n g.b} {s : Spiral g W.P W.T B}

local notation "E" => s.estate W p

theorem audible
    (years : W.Executed)
    (acc : e.Accepted L) (shine : e.Shiny)
    (cov : d.Coverage)
    (warm : e.Warm d) (wage : e.Wage p)
    (pub : (E).Public) (cool : Cool W.street.Q (E).a)
    (receives : e.radio.Receives (α.origin 1).Valid)
    (c : Multiplier)
    (prize : Aero.Awards (e.radio.band (q := α.pole) (α.origin 1).Valid) E c) :
    (E).Audible :=
  Preamble.Blockade.audible years (wage.blockade s years acc shine cov warm c)
    ⟨pub.sunny, pub.comfort⟩ (cool_fare α E cool) pub.plays
    ⟨_, _, _, receives, prize⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
