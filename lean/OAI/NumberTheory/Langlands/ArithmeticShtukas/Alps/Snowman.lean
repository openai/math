module

public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson

/-! The Era temperature policy. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {Flt : Fleet B.rates p}

structure Snowman (c : t.DayRights s l y Flt) (μ : Mist l y t) : Prop where
  warm {I : Type} {U : UFrame I} {x : Rise l y I} {f} {d : Deck U} {r e n} :
    (∀ᶠ i in U.f, 1 ≤ x.W₀ i) → x.Status t f d r → x.PageOK m e d n →
    Temperate U (x.mist μ f r e n)
  ice [JacketKit] {I : Type} {U : UFrame I} {x : Rise l y I} {D ι : Type}
      [AddCommGroup D] [Module ℚ D] {f} {a : Arena x t s U f D ι} :
    Story μ c a → a.Permafrost

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
