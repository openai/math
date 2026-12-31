module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.Polar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Wage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Market
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.RevivalLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors

/-!
# Bring the row wages to bear on the pin challenge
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

open Supply Emission Mountain Podium PinBroker Probe

variable [MintLaw] {α : Preamble W} {e : Ephemeris α}

lemma Hop.Purse.resist {b : Hop α U} {x : b.Awards}
    (p : b.Purse e x) (h : Disarmed b (x.wage false)) (z : g.setup.Space) :
    ∃ t : Tripod b, ¬ Erupts t.link α.b.face (x false eraNative z) := by
  obtain ⟨t, guard⟩ := h
  refine ⟨t, guard _ ⟨z, fun _ => rfl⟩ ⟨(-Complex.I) • z, ?_⟩⟩
  intro X
  obtain ⟨_, _, _, m⟩ := p false ∅ isCompact_empty
  have h := (m.left.allowance _ eraNative_fits).scalar (w := z)
    (-Complex.I) (Set.mem_univ _) (Set.mem_univ _) X
  refine (congrArg Complex.re h).trans ?_
  simp

open scoped Flume Shuttles
variable [HaveLocale] [Flume] [Shuttles]
  [∀ R : Wall.Roster, Wall.WTProgram R]
variable {C : Census} {p : Townhall W.toAgora C}
  {B : Basic F g.n g.b} (s : Spiral g W.P W.T B)

namespace Lane

abbrev Company (b : Lane α U V) := ∀ d, b.Workers d
abbrev paidOut (b : Lane α U V) (r : b.Layout) (x : Company b) : b.toHop.Awards :=
  fun d => (b.voyage r).bill (x d)

variable {b : Lane α U V} {r : b.Layout}

lemma farePlay (w : e.Wage p) (m : e.Market)
    (ok : b.OK) (hr : b.Valid r) (c : Multiplier) :
    ∃ x : b.Company, b.Fair (s.estate W p) c (B.paint g.setup) (x false) ∧
      b.toHop.Purse e (b.paidOut r x) := by
  obtain ⟨z, V, n, get⟩ := w
  choose x due cash using fun i =>
    get (b.p i) (b.w i) (b.tape.strip i) c (ok.rows i) (ok.strips i 0)
  let y : b.Company := fun d i => x i d
  refine ⟨y, ?_, ?_⟩
  · intro i
    refine (due i false _).trans ?_
    unfold Ephemeris.due
    erw [Basic.read_paint]
    rfl
  · intro d A comp
    have cl := comp.closure
    exact ⟨V A, n A cl, z, m b ok r hr d A (V A) z (y d) (y (!d))
      (fun i => cash i A cl d)⟩

end Lane

variable [MarketLaw] [RevivalLaw] [W.B.Valid] [DG.Db.Law] [DG.RoofLaw] [PricingAPI]
  {L : Daylight g.setup} {d : Iris.Dealer g.setup}

theorem Ephemeris.Wage.blockade (w : e.Wage p) (years : W.Executed)
    (acc : e.Accepted L) (shine : e.Shiny) (cov : d.Coverage) (warm : e.Warm d)
    (c : Multiplier) :
    α.Blockade (s.estate W p) c (B.paint g.setup) := by
  intro I J U V b ok r hr
  obtain ⟨x, hx, money⟩ := Lane.farePlay s w (MarketLaw.market acc warm) ok hr c
  exact ⟨x false, hx, money.resist
    (RevivalLaw.revives years acc shine cov warm ok.hop money) _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
