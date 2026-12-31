module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.EquivDefs

/-! # Isomorphism and equivalence of arithmetic maps -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable {R S : Arith}

structure TMap.Iso (m n : TMap R S) where
  c : TI m.cT n.cT
  g : TI m.gT n.gT
  fiber (X : R.C) :
    S.η.map (c.app X).hom ≫ₐ (n.fiber.app X).hom =
      (m.fiber.app X).hom ≫ₐ (g.app (R.η X)).hom

abbrev MapIso (m n : Map R S) := TMap.Iso m.toTMap n.toTMap

structure AddMap.IsEquiv (m : AddMap R S) : Prop where
  c : m.c.IsEquiv
  g : m.g.IsEquiv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
