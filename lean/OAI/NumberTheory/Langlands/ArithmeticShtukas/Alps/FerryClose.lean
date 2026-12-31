module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Boating
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SailLaw.SailActivation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SundayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FlorinClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.MallClosure

/-! # Bare ferry activation -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}

theorem ferryLaw [JacketKit] {c : t.DayRights s l y Flt} {μ : Mist l y t}
    (snow : Snowman c μ) (sep : ∀ a, Display.Separable a t.pod) :
    FerryLaw c := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := Forge.DialLaw.proved
  have := SailLaw.proved
  have := sundayKit
  have := florinLaw
  have := porcelainSummons
  have := mallKit
  intro _ _ _ _ _ _ h k
  exact boating snow sep h k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
