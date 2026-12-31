module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.ArithmeticGeometry.Langlands.DenomCat.DC.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpectatorLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Funding denominator objects

Proof seam: the tensor category of denominators can be realized in a
strong extension, compatibly on the old bundles.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ArithmeticGeometry.Langlands.DenomCat

def Funded (R : Arith) : Prop :=
  ∃ (r : Admits R.B),
    (∀ u, Bundle.Neutral u → Bundle.rank u = 1 → r.good u) ∧
    ∃ (S : Arith) (m : Map R S) (F : TFun (DC r) S.B),
      Full S ∧ Trimmed S ∧ m.Strong ∧
        Nonempty (TI ((TFun.id _).seq m.bundleT) ((DC.embed r).seq F))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
