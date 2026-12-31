module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Colors
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# Activate price agreement
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac
open Wall Custodian Teller Mitten

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {x : Rise l y I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop}
    {f : Face} {D ι : Type}
    {Flt : Fleet B.rates p}
    {μ : Mist l y t}
    {c : t.DayRights s l y Flt} {a : Arena x t s U f D ι}
    [AddCommGroup D] [Module ℚ D]
variable [JacketKit]

attribute [local instance]
  Author.Closure.linkKit
  Custodian.printingKit
  Dust.chartKit

theorem Story.colors (h : Story μ c a) (frost : a.Permafrost) (k : a.Trail) : k.Colors := by
  exact h.prices frost k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
