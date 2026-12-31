module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Generous
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light

/-!
# Compatibility target for era wages on activation-ready donors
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

  {W : Hanger g}

variable [MintLaw] [Probe.PricingAPI] [DG.RoofLaw]

def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Golden (x : Estate W.street) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Capsule → c.Light →
    ∀ d d' hd hd' ha ha',
      c.ShiftPay x d hd ha → c.ShiftPay x d' hd' ha' →
      ∀ b : Spark g, b.Short →
      ∃ P : Pact W S (h.next hs), P.Pot c b
        (c.gratuity x d hd ha) (c.gratuity x d' hd' ha')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
