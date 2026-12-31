module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Barque
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Finale
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure.PGKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure.WickClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CouloirClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.AnvilClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.VintageClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.OpenAirClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure.HemClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.VaultClosure
import OAI.CategoryTheory.Langlands.DensityClosure

/-!
# Closure: raw-station lifting
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open PIT Supply Place Rush Lander Alps Coat Tyrol

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable [JacketKit] [Dust.ChartKit] {Fl : Fleet B.rates p}
variable {day : t.DayRights s l y Fl}

theorem barque {μ : Mist l y t}
    (snow : Snowman day μ) (sep : ∀ a, Display.Separable a t.pod) :
    Barque day := by
  have := DayLaw.proved
  have := bareHand
  have := Emission.bareDepotLaw
  have := haveCastLaw
  have := haveCanvasLaw
  have := CanvasLaw.pricing
  have := CanvasLaw.sealLaw
  have := CanvasLaw.prism
  have := CanvasLaw.mint
  have := Test.rfLaw
  have := plazaKit
  have := Cart.Design.anvilLaw
  have := Cart.Design.vintageLaw
  have := Closure.horizon
  have := Closure.pgKit
  have := Closure.wickKit
  have := Alps.cairnKit
  have := Closure.hemKit
  have := vaultKit
  have := openAir
  intro I J U V x f b M k n h w
  exact finale snow sep h w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
