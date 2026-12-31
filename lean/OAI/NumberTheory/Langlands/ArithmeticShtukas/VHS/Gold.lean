module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Quorum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Native
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Dispatch

/-!
# Estate wages on the era-native room plan
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest Emission

abbrev plan := eraNative.stack

lemma plan_sound : plan.Sound := eraNative_fits.stack

lemma plan_edge : plan.X.Edge plan.Y :=
  ⟨plan_sound.x, plan_sound.y, le_rfl, plan_sound.seed_le, by
    change Galley.Layout.Frequent (eraNative.rolesTest ∩ eraNative.rolesTest)
    simpa only [Set.inter_self] using eraNative_fits.rolesTest⟩

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  (c : Cumulus W S h hs)

abbrev Pool := Bonus (bareDepot W.bg.N.op .direct) c.v

variable (b : Spark g) (ι : Bool) {I : Type} {U : UFrame I}
  (i : Node (W.G S (h.next hs)) U) (w ν : I → Multiplier)
  (B : Pool c)

abbrev baseFee :
    (plan.Y.venue (vc (W := W) c.d w) U (side b ι).face i.data).C.Obj → ℂ :=
  B.read w ν (side b ι) b.union (i.stop b.union)

abbrev feeX :
    (plan.X.venue (vc (W := W) c.d w) U (xy b ι).fx i.data).C.Obj → ℂ :=
  baseFee c b ι i w ν B ∘ (plan.X.grow plan.Y _ _ _ _).obj

abbrev feeY :
    (plan.Y.venue (vc (W := W) c.d w) U (xy b ι).fy i.data).C.Obj → ℂ :=
  baseFee c b (!ι) i w ν B

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
