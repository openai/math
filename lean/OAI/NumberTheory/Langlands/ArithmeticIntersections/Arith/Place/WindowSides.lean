module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.CategoryTheory.Langlands.SwapRight

/-! Left and right cylinders in a reduced tensor product. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : R.Place) (a b : ℝ) (A B : R.Bundle)

/-- Place a cut from the left reduced factor. -/
def lft (X : Sb (v.reduce a b A.obj)) : Sb (v.reduce a b (A.tensor B).obj) :=
  (tSwapRight A.obj (v.window a b) B.obj).hom.push ((tRight B.obj).sub X)

/-- Place a cut from the right reduced factor. -/
def rgt (Y : Sb (v.reduce a b B.obj)) : Sb (v.reduce a b (A.tensor B).obj) :=
  (tAssoc A.obj B.obj (v.window a b)).inv.push ((tLeft A.obj).sub Y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
