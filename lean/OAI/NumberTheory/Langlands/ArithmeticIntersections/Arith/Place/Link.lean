module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

/-!
# Linked places

Two places are *linked* if their respective lines of the same degree
are coherently isomorphic. No compatibility with the steps is required.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


variable {R : Arith}

/-- A coherent identification of lines at equal degrees. -/
structure Link (v w : R.Place) where
  iso {a b : ℝ} (h : v.weight * a = w.weight * b) : IsoA (v.line a) (w.line b)
  zero (h : v.weight * 0 = w.weight * 0) :
    (iso h).hom ≫ₐ w.lineUnit.hom = v.lineUnit.hom
  mul {a b c a' b' c' : ℝ} (h : a + b = c) (h' : a' + b' = c')
      (ha : v.weight * a = w.weight * a')
      (hb : v.weight * b = w.weight * b')
      (hc : v.weight * c = w.weight * c') :
    (v.lineMul h).hom ≫ₐ (iso hc).hom =
      ((iso ha).hom ⊗ₐ (iso hb).hom) ≫ₐ (w.lineMul h').hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
