module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Category of bounded-slope bundles

Under the closure hypothesis `[R.BsClosed]`. `R.bs` is the full subcategory
of `R.B`, so forgetful tensor functor is `R.bs.inclT`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class BsClosed (R : Arith) : Prop where
  zero : (0 : R.Bundle).BoundedSlopes
  bip {A B : R.Bundle} :
    A.BoundedSlopes → B.BoundedSlopes → (A.bip B).BoundedSlopes
  unit : R.unit.BoundedSlopes
  tensor {A B : R.Bundle} :
    A.BoundedSlopes → B.BoundedSlopes → (A.tensor B).BoundedSlopes

variable (R : Arith) [R.BsClosed]

@[instance_reducible] def bs : FullSub R.B where
  mem := Bundle.BoundedSlopes
  zero := BsClosed.zero
  add := BsClosed.bip

/-- The category of bounded-slope bundles of `R`. -/
abbrev Bs : Ac := R.bs.cat

instance : R.bs.MulClosed := ⟨BsClosed.tensor⟩
instance : R.bs.UnitClosed := ⟨BsClosed.unit⟩

variable {R}

/-- Forget slope bounds. -/
abbrev bsBundle (A : R.Bs) : R.Bundle := A.1

lemma bs_boundedSlopes (A : R.Bs) : (bsBundle A).BoundedSlopes := A.2

/-- Bundle as an object of the category with bounded slopes. -/
abbrev Bundle.inBs (A : R.Bundle) (h : A.BoundedSlopes) : R.Bs := ⟨A, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
