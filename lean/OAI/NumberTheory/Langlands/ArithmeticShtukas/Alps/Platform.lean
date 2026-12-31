module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lobby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Vote

/-!
# D and EP platforms

A name for the full selection of generator rules and reader for
a D or Epic Season, before deciding what inventory to use. Thus
`Lobby.full` gives literally the relevant `bill`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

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


namespace Rise

/-- Platform in D. -/
@[instance_reducible]
def Season.Vase.platform [AddCommGroup D] (z : j.Vase s r U f D ι)
    (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ) (p : x.Reads) :
    Lobby (x.engine s r) D ι where
  edict := z.edict rd v H (z.beta rd v)
  reader := z.watch rd v p
  hedge := rd.hedge v U f H
  stamp := (((x.dYears t s).stage U).bill f r).stamp

/-- Bare platform in D. -/
abbrev RawD.platform (rd : x.RawD s r) (v : t.Valid) (U : UFrame I)
    (f : Face) (H : I → ℝ) (p : x.Reads) :=
  (x.mug s r U f).platform rd v H p

/-- Platform in EP. -/
@[instance_reducible]
def Season.Glass.platform {n : x.Pages m} (e : j.Glass s hp n U f D ι) :
    Lobby (x.epEngine s hp n) D ι where
  edict := e.edict
  reader := e.reader
  hedge := e.bill.grove.hedge
  stamp := e.bill.stamp

end Rise

abbrev Arena.platform [AddCommGroup D] (a : Arena x t s U f D ι) (p : x.Reads) :=
  a.vase.platform a.rd a.v a.H p

abbrev Arena.Trail.platform {a : Arena x t s U f D ι} (k : a.Trail) :=
  k.glass.platform

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
