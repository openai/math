module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Darkening by a negative unit form

Think of u = −d for a nonnegative divisor d. Then
`A.dark u` is the integral subobject A(−d) of A.
We also give the operation on arbitrary coherent subobjects.
Always use with u nonpositive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Scale a bundle down by a nonpositive unit form,
viewed as an integral subobject. -/
def Bundle.dark (A : R.Bundle) (u : R.UnitForm) : Sb A.obj :=
  A.shadow (u +ᵥ A.form)

/-- Scale a subobject down by a nonpositive unit form.
Use mainly when X is a bundle. -/
def Form.eclipse (u : R.UnitForm) {X : R.C} (S : Sb X) : Sb X :=
  (tLUnit _).hom.push ((R.unit.shadow u).tensor S)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
