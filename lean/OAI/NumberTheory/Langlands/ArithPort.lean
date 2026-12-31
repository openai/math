module

public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-! Bundle ports. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

/-- An integral identification of a bundle tensored by a passive bundle
with a target bundle; modulo iso on the passive factor. -/
abbrev BPort {R : Arith} (A B : R.Bundle) := Port A.inB B.inB

variable {R : Arith} {A B : R.Bundle}

/-- Cylinder extension of a generic cut.

No neutrality or rank requirement. -/
noncomputable def Port.cut (p : Port A.inB B.inB) (X : A.Cut) : B.Cut :=
  let q := Quotient.out p
  (R.gen.iso q.iso).hom.push ((tRight _).sub X)


namespace Port

/-- Build a port with an isomorphism in the coherent category.
Reduces to `Port.mk` after unfolding the bundle category. -/
def bmk (D : R.Bundle) (e : IsoA (A.tensor D).obj B.obj) : BPort A B :=
  mk D.inB (Arith.isoObj e)

def binl (A D : R.Bundle) : BPort A (A.tensor D) := inl A.inB D.inB

end Port

end OAI.NumberTheory.Langlands
