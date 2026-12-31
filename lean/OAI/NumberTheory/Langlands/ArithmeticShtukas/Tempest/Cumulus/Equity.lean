module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.VoyagePlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Equitable

/-!
# Thin-quarter comparison hypothesis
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

def Equity {D : Depot W.bg.N.op} (B C : Bonus D c.v) : Prop :=
  ∀ ⦃r : Regatta⦄, r.Brisk → ∀ ν : Multiplier,
    let w := c.d.lateW (B := W.bg) r
    let k := (c.d.helm W.shop r).intern
    B.Equitable C (d := w) (fun _ => ν) k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
