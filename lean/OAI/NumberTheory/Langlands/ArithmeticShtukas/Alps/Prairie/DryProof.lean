module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Incline
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Flotilla
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie.Login
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sandbar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Monsoon

/-!
# Drydock via Prairie
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season
variable [JacketKit]

namespace Prairie
variable (P : Prairie μ c)
include P

variable [Dust.ChartKit]

variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)

theorem paidDock : DrydockPaid μ c pay where
  canopy _ _ h := P.canopy pay h
  narrow _ _ _ h h' u e := P.narrow pay h h' e u
  replay _ _ _ d h h' := P.paid_replay monsoon pay h d h'
  incl k := P.paid_incl pay k

theorem dock : Drydock μ c where
  incl h := P.thin_incl h
  replay _ _ _ _ _ _ h h' := P.thin_replay monsoon h h'
  paid p := P.paidDock p

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
