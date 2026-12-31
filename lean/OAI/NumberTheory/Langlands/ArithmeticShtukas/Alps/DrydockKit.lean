module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman

/-!
# Interface for D/D posting and cabin width canopy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open Place

class DrydockKit : Prop where
  dock [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t} [JacketKit] :
    Snowman c μ → Drydock μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
