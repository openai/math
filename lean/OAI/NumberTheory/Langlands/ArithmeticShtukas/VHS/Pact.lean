module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise

/-!
# Era-wide contact authorization for the vertical case

For one spark, the palette domain and tariff card, and a recipe
ticket distribution on **every** era frame. This is a syntax layer;
predicates (movement, release, wage) impose conditions on its
restriction to the eras and maneuvers we do need.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)


abbrev Craft := Ship W.store (W.gsys S s).op

structure Pact extends Gear g where
  issue {I : Type} (U : UFrame I) (x : Craft W S s) (v : I → x.View) :
    Poll (W.G S s) U (x.years W.shop v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
