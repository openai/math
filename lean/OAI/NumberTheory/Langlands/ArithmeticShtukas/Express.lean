module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Polar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Crosswind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hero
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day

/-! # Polar express timetable -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false


namespace Tyrol

class ExpressKit : Prop where
  valid [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m} {s : g.Shop}
      {Flt : Fleet B.rates p} [JacketKit]
      {μ : Mist l y t} {c : t.DayRights s l y Flt}
      [Dust.ChartKit] {f : Face} :
    Snowman c μ → (∀ a, Display.Separable a t.pod) →
    FerryLaw c → Crosswind c → Oxygen t c.mood.polished s l y f →
    (express c f).Valid (f.light (dims S))

end Tyrol

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {f : Face}


namespace Alps.Rise

variable {I : Type} {U : UFrame I} {d : Deck U} {x : Rise l y I} {r : x.Forms t}

lemma Port.trim_stay {hp} (ox : Tyrol.Oxygen t hp s l y f) (h : x.Port t f d r) :
    x.Stay t f d (x.trim r) := by
  rw [h.trim_eq]
  exact h.stay ox

end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas
