module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Solenoid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman

/-!
# Tale integrity through guard width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open Supply Place

class Hilt : Prop where
  passes [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t} [JacketKit]
      (σ : Snowman c μ) {f : Face} {I : Type} {U : UFrame I} {x : Rise l y I}
      {D ι : Type} [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι} :
    Tale μ c a → a.Passes a.H

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
