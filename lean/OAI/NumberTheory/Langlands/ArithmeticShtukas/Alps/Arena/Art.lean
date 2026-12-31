module
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
public import OAI.NumberTheory.Langlands.Chinaware
import OAI.NumberTheory.Langlands.Pour
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Porcelain activation

Closure with PIT.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}
variable [AddCommGroup D]

variable [VelocityKit.{0}]

attribute [local instance] PIT.openWater PIT.harborCore PIT.bareHand

theorem to_vitrified (k : a.Manor) (h : a.Permafrost) : a.Vitrified := by
  exact cast_vitrified k h

theorem to_ceramic (k : a.Manor) (h : a.Permafrost) : a.Ceramic := by
  exact cast_ceramic k h

variable [JacketKit] [Module ℚ D] {Flt : Fleet B.rates p}
variable {μ : Mist l y t} {r : t.DayRights s l y Flt}

theorem to_porcelain (z : Story μ r a) (k : a.Manor) (h : a.Permafrost)
    (b : a.Burnished) : a.Porcelain := by
  exact cast_porcelain z k.toEstate b (to_vitrified k h) (to_ceramic k h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
