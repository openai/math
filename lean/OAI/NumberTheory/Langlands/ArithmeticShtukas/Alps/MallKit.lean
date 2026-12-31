module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Mall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.Stay

/-! EP merchant service API under GLOBE+. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open LatticeModifications Place Supply PIT

class MallKit : Prop where
  mall [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {I : Type} {U : UFrame I} {x : Rise l y I} {m : Actual B p} {t : Timbral m}
      [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
      {Flt : Fleet B.rates p}
      {μ : Mist l y t} {c : t.DayRights s l y Flt}
      {D ι : Type} [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι}
      (sep : ∀ z, Display.Separable z t.pod)
      (σ : Snowman c μ) (run : Story μ c a) :
    a.Mall

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
