module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Equity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Gratuity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule

/-!
# Vertical comparison route for all era capsules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Tranquil (x : Estate W.street) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Capsule →
    ∀ d hd ha e he hb,
      c.Equity (c.gratuity x d hd ha) (c.gratuity x e he hb) →
      (c.gratuity x d hd ha).Peace (c.gratuity x e he hb)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
