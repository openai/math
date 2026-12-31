module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Model

/-! # Common seed graph for a bare D station -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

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
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

abbrev RawD.pod (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (f : Face) :
    Tyrol.Pod x f where
  G := (rd.hedge v U f x.W₀).grove.seeds f.plainHead.eff
  v p := ((rd.platform v U f x.W₀ p).full.scene _).sec .direct
  gen p := ((rd.platform v U f x.W₀ p).full.scene _).gen .direct

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
