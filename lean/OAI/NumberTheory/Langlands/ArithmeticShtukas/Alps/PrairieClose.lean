module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Story.Plot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose

/-!
# Prairie closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place

attribute [local instance]
  agenSummons ceramicSummons PIT.openWater PIT.harborCore
  Custodian.printingKit Author.Closure.linkKit

theorem prairie
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t} [JacketKit]
    (σ : Snowman c μ) : Prairie μ c := by
  exact {
    printing := inferInstance
    till := inferInstance
    fertile := fun run =>
      run.tract (AgenSummons.manor run)
        (CeramicSummons.vitrified σ run)
        (CeramicSummons.ceramic σ run)
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
