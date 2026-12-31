module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus

/-!
# Bonus at era capsule for one donor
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

variable (x : Estate W.street) (d : Donor W.T.K)
variable (hd : d.p ∉ g.S₀) (ha : d.p ∉ S)

def gratuity : Bonus W.street.D c.v :=
  (c.reader d hd ha).bonus (px h hs) (py h hs) c.U (x.a d hd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
