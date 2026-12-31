module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower

/-!
# Sights for comparing at the slot mesh

Fix one additive category for an era, with a functor out (sight)
at each reading. In the paid case our objects are strips already
killed pointwise by a scalar for the original width; crucial for
comparing readings at different slots, because we can be working at
larger heights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season
open LatticeModifications Place Supply PIT Coat
open scoped Ac
open Wedge

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {r : x.Forms t} {j : x.Season}

variable (j U) (rd : x.RawD s r) (v : t.Valid)

abbrev tick (j : x.Season) (t : Timbral m) :=
  fun i => (j.lamp t i).τ

abbrev lobby :=
  Salon.slender (j.eyes t) (j.ridgeAir t U) (rd.storage v j.L) (j.tick t)

/-- The common salon for comparing mesh readings. -/
@[instance_reducible]
def salon : Ac.{0} := (j.lobby U rd v).cat

/-- Sight at each reading of this era. -/
def sight (p : x.Reads) : Sight (j.salon U rd v) :=
  ⟨_, (j.lobby U rd v).realize ((x.pose v p).reel j U rd)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season
