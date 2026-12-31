module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Seaport
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SailLaw.SailActivation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SundayClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FlorinClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.MallClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.PlayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Marina
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CouloirClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HutchClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AuroraClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.ExpressClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FordingClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.BarqueClose

/-!
# Upper station motion closure
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander

set_option autoImplicit false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}

open Alps Cart

theorem seaport [JacketKit] (c : t.DayRights s l y Flt)
    (sep : ∀ a, Display.Separable a t.pod) : Seaport c := by
  have := auroraKit
  obtain ⟨μ,snow⟩ := AuroraKit.snowman c
  have := haveCanvasLaw
  have := haveCastLaw
  have := Forge.DialLaw.proved
  have := SailLaw.proved
  have := sundayKit
  have := florinLaw
  have := porcelainSummons
  have := mallKit
  have := sealLaw
  have := DayLaw.proved
  have := Lab.BookLaw.proved
  have := Chord.playLaw
  have := Dust.chartKit
  have := Teller.Close.deposit
  have := Author.Closure.linkKit
  have := corniceKit
  have := cairnKit
  have := hutchKit
  have := expressKit
  have := holidayKit
  apply seaport_of_barque snow sep
  intro _ _ _ _ _ _ _ _ _ _ eq ld
  exact Icarus.barque snow sep eq ld

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
