module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Treasure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BadgerSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.Money
public import OAI.NumberTheory.Langlands.LatticeModifications.CargoAuth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear.Flicker
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Wardrobe.Invite
import OAI.NumberTheory.Langlands.Clime
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Clear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Sale.Warranty

/-!
# Fund the era payroll

Voucher acceptance + the pricing ride give the fee ledgers on a through voyage.
Extra beyond the native wages: the very same through bill has merchant credentials,
providing control over room changes. Read the terminal wage on the space of colours.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {I : Type} {U : UFrame I}

open Vice Cumulus Choreo

namespace Embark

variable (q : Embark W S h hs U)

open _root_.Filter Badger
open MGL

-- The row bill of terminal wages (labelled at the donor).
def counter {E : Type} {f : Face} (r : q.Hour E f) :
    RowAward q.team (Episode.diagonal q.V) (q.ep.headliner q.hut) f E :=
  fun j k => r j (fun h => k.layouts q.team ⟨j,h⟩)

lemma counter_bill {E : Type} {f : Face} (r : q.Hour E f) :
    q.voyage.bill (q.counter r) = q.claim r := rfl

lemma SetSail.warm {q : Embark W S h hs U} (s : q.SetSail)
    {T : Bundle g q.d.p → Prop} (lan : Lantern T) :
    ∀ᶠ j in q.V.f, T ((q.tune.site (q.ep.T j)).s.q.tag) :=
  letI := q.c.can
  let ⟨_, _, lit⟩ := lan _ dawn_lids
  Gear.warm _ _ _ _ _ (projects s.landed.toGuided) _ lit

open scoped Flume Shuttles

variable [HaveLocale] [Flume] [Shuttles] [∀ R : Wall.Roster, Wall.WTProgram R]
  {c : Census} (y : Townhall W.toAgora c)

abbrev label := W.scope q.d q.hd
abbrev centre := y.sash q.d q.hd
abbrev place := y.slot q.d q.hd
abbrev rate := g.perAnnum q.tune.D.σ

def shifts (f : Face) : q.Hour q.label.Weight f :=
  fun j => (q.centre y).chips (q.place y) f q.ep.f (q.ep.T j) (q.ep.W j)

-- Station's through-claim basis (terminal wages read on common space).
def script : q.Ledger := fun i j n w =>
  q.shifts y (side q.b i).face j n (q.label.read w)

variable [MoneyKit]

lemma paint {b : Basic F g.n g.b} (e : Spiral g W.P W.T b)
    (h : q.Verified (q.script y)) : q.Funded (e.estate W y) := by
  refine ⟨_, h, b.paint g.setup, fun i j => ?_⟩
  unfold script
  erw [Basic.read_paint]
  -- native identification, as in `Sash.chips_worn`
  rfl

abbrev wings (i : Bool) := q.shifts y (side q.b i).face

abbrev Room (B : BoxOffice.Board) (A V) :=
  (q.ep.Wardrobe (u := q.hut) q.D (q.place y) q.tune
    q.xyTemp.X.ray q.xyTemp.Y.ray B :) q.streets A V q.rate
    (q.counter (q.wings y q.ι)) (q.counter (q.wings y (!q.ι)))

variable {q y} {B : BoxOffice.Board} [TicketKit] {z : Iris.Dealer g.setup}

public theorem SetSail.funded {T : Bundle g q.d.p → Prop}
    {b : Basic F g.n g.b} (e : Spiral g W.P W.T b)
    (s : q.SetSail)
    (app : q.Recital y z)
    (sale : (y.sash q.d q.hd).Sale (y.slot q.d q.hd) B T) (lan : Lantern T)
    (auth : (y.warranty q.d q.hd).tape.CargoAuth (W.fleet q.d.p) B) :
    q.Funded (e.estate W y) := by
  apply q.paint
  intro A cp
  obtain ⟨V,v,clear⟩ := Gold.uniform_clear (S := g.setup) cp.closure
  have clothes : q.Room y B A V := sale.wardrobe (s.warm lan) cp.closure (clear _)
  have paid := (clothes.invite (voy := q.voyage) (q := q.grants) :)
    app auth s.air s.red (s.depart app).2
  rw [counter_bill, counter_bill] at paid
  exact ⟨_, v, _, paid.outlook⟩

end Embark
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
