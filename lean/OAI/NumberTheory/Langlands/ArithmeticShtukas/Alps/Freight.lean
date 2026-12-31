module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.TwinBooth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SendShelf

/-!
# Packaging Tower actors in one maze

The interpretation of `Maze.Finance.paid` and of the two bare actors
together with moves on the records across all three.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Mitten Cabinet Teller Wall Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {f : Face}
variable {z : Island l y}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t} {M : Maze t c.mood z L Q}

def terminalKey (Q : Counter K f) : Login Q Idle Q.Yaw where
  idle := bareHead f
  color := Q.ledger.heading
  bill := Q.bill
  key := relief.reindex 0 (fun _ _ => Q.costs.E.zero_mem)

structure Freight (c : t.DayRights s l y Flt) (μ : Mist l y t)
    (M : Maze t c.mood z L Q) (U : UFrame I) where
  fin : M.Finance c.amber.valid
  k : Maze.Floor z U
  r : k.x.Forms t
  tower : k.Tower μ f r

namespace Freight

variable [JacketKit]
variable (d : Freight c μ M U)

abbrev wide := d.tower.stay.bare c d.k.H
abbrev thin := d.tower.stay.thin c
abbrev paid := d.fin.paid d.k d.tower

abbrev twin (α : d.k.x.Reads) :
    TwinBooth (terminalKey Q) d.paid.engine :=
  ⟨d.wide.platform α,d.paid.platform α⟩


lemma taleThin : Tale μ c d.thin := .thin d.tower.stay
lemma taleWide : Tale μ c d.wide := .wide M d.fin d.k d.tower
lemma talePaid : Tale μ c d.paid := .paid M d.fin d.k d.tower

abbrev pod := d.thin.rd.pod c.amber.valid U f

abbrev FareDown (α : d.k.x.Reads) :=
  (d.twin α).both.bare.C ⟶ (d.pod.v α).C

abbrev stall {α} (a : d.FareDown α) :=
  (d.twin α).stall (A := d.pod.v α) a

variable (t' : d.paid.Trail)

lemma clear : d.k.x.Clear μ f d.k.deck d.r d.k.H t'.e t'.n := t'.seen

abbrev wake : d.thin.Trail := ⟨t'.e,t'.n,(d.clear t').toPageOK,t'.spin⟩

abbrev target : TwinBooth (terminalKey Q) t'.engine :=
  ⟨(d.wake t').platform,t'.platform⟩

open Lab

abbrev narrowHall (α : d.k.x.Reads) := (d.thin.platform α).scene (orthant f)
abbrev wideHall (α : d.k.x.Reads) := (d.wide.platform α).scene (orthant f)
abbrev wageHall (α : d.k.x.Reads) := (d.paid.platform α).scene Q.footing.cone

abbrev Down := SendsTo d.wide.hedge d.thin.hedge

def Discount {α} (a : d.FareDown α) :=
  ∃ u : d.Down, Direct (d.wideHall α) (d.narrowHall α) (u.graph.box (.id _)) a

structure Paid {α} (a : d.FareDown α) (n : ℕ) : Prop where
  discount : d.Discount a
  trim : Trim (d.narrowHall α)
  valid : (d.twin α).both.Valid n

end Freight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
