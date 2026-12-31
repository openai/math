module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pays

/-!
# Light yields Era stock dawn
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

variable {c}

lemma Light.sound (l : c.Light) : c.v.Sound := by
  intro _ U d _ _ hp h
  exact (l.lights U .vert d).dawn hp h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
