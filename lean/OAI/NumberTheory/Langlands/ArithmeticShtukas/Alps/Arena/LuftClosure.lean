module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Parrot
public import OAI.NumberTheory.Langlands.Keep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Ascent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Hangar
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable [AddCommGroup D] {a : Arena x t s U f D ι}

variable [VelocityKit.{0}]

attribute [local instance] PIT.drawTrace PIT.crosswind PIT.openWater

theorem surely_flies (pod : m.toPodium.Charter s) (h : a.Estate) :
    a.Flies := by
  exact ascent pod h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
