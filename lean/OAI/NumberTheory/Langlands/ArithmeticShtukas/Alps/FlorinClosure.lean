module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Backing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exchange
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin.BackerStep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.LatchClose
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! Era minting closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place

theorem Florin.backer
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m}
    {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}
    {μ : Mist l y t} {c : t.DayRights s l y Flt}
    (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ) :
    Backer μ c := by
  let := Dust.chartKit
  let := latchKit
  let := closingSummons
  let := prizeSummons
  let := nickelSummons
  exact backerStep sep σ

theorem florinLaw : FlorinLaw := by
  constructor
  intros
  apply Florin.Backer.bank
  exact Florin.backer ‹_› ‹_›

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
