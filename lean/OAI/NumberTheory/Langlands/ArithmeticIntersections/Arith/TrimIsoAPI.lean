module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Extending comparison from bundles
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- A comparison on bundles extends to a comparison of maps on a dense trimmed arithmetic. -/
class TrimIsoAPI : Prop where
  extend {R S : Arith} [IsDense R] [Trimmed R] (m n : Map R S)
    (i : ∀ A : R.Bundle, IsoA (m.c A.obj) (n.c A.obj))
    (naturality : ∀ (A B : R.Bundle) (f : Mor A.obj B.obj),
      m.c.map f ≫ₐ (i B).hom = (i A).hom ≫ₐ n.c.map f)
    (mul : ∀ A B : R.Bundle,
      (m.tc.mul A.obj B.obj).hom ≫ₐ (i (A.tensor B)).hom =
        (i A).hom ⊗ₐ (i B).hom ≫ₐ (n.tc.mul A.obj B.obj).hom)
    (unit : m.tc.unit.hom ≫ₐ (i R.unit).hom = n.tc.unit.hom) :
    ∃ e : MapIso m n, ∀ A : R.Bundle, e.c.app A.obj = i A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
