module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Letter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts

/-!
# Maker-side warranty at a mixer

Low interface. Caller may identify these geometric data inside a station.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open ArithmeticIntersections Arith LatticeModifications Supply Solo Exchange.Glacier
open scoped Flume Shuttles

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Flume] [Shuttles] [Brew] [Blend]
  [∀ R : Wall.Roster, Wall.WTProgram R]
  {g : Config F}

open Windrose Moray

abbrev session (W : Hanger g) (m : Windrose.Mixer g W.T.K)
    (hq : m.v.clear.p ∉ g.S₀) (sd : g.setup.Strong m.v.clear.p) :=
  W.levelVisit m.v.clear hq sd ⟨m.v, []⟩ m.w.xy.shape m.w.color

/-- Authorization to issue maker letters for the exercised X-slot at the
mixer, X = right = back (Windrose `y`). This does not presume a full
station; it's parameterized by the joint appointment, unary slot geometry,
Shelf and budget range. The Maker chip rate is quoted at the rank stage.
-/
def Mama (W : Hanger g) (D : Daylight g.setup) (r : Wall.Reservoir) (c : Census) : Prop :=
  ∀ (p : Townhall W.toAgora c) (B : Basic F g.n g.b)
    (e : Spiral g W.P W.T B.mate)
    (o : (e.estate W p).Payroll),
    W.street.Sunny → (e.estate W p).Comfort →
    (e.estate W p).NearAccounts o → o.Horizontal →
    ∀ (m : Windrose.Mixer g W.T.K), m.a.Valid m.b →
    ∀ i jx j, License W.Rgov m.b m.a m.w i jx j →
    ∀ hq sd (s : Clearance.Shelf g (W.scope m.v.clear hq)),
      s.Prepared r → s.salon.flare.Festival r →
      let P := session W m hq sd
      let G := m.w.y.shape
      P.Viable → (P.patch MainIdx).Fits ⊤ G P.face i →
      P.CoversPanel G →
      ∀ K, Cove (g.arcRise P.l) K P.t G m.b.twin.slot →
      ∀ a, 0 < a → a < s.pantry.rate D K →
      ∀ μ, Letter P G (P.Punch D r s.pantry K G m.b.twin.slot)
        a i .direct (g.clock.totalDim / 2)
        (o.wide m.v μ (m.w.y.palette mainU) (m.w.xy.palette mainU) i j m.q.d m.q.good
          ((e.estate W p).galaxy.orbit _ _).z)
        B

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
