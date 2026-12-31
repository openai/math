module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Torsion category

`R.Tors : Ac` the torsion full subcategory, measured by degree.
`R.forgetTors` the inclusion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith)

/-- Torsion full subcategory. -/
@[instance_reducible] def torsSub : FullSub R.C where
  mem := IsTorsion
  zero := inferInstance
  add _ _ := inferInstance

instance : R.torsSub.Stable := by
  refine R.torsSub.stable_of_chosen ?_ ?_
  · intro X Y f (h : IsTorsion X) _
    exact inferInstanceAs (IsTorsion f.ker.obj)
  · intro X Y f _ (h : IsTorsion Y)
    exact inferInstanceAs (IsTorsion f.range.quot)

instance : R.torsSub.MulClosed where
  mul := fun {X Y} (_ : IsTorsion X) _ => inferInstanceAs (IsTorsion (X ⊗ₒ Y))

/-- Category of torsion objects. -/
abbrev Tors : Ac := R.torsSub.cat

/-- Forgetful functor from torsion category. -/
abbrev forgetTors : AF R.Tors R.C := R.torsSub.incl

instance (X : R.Tors) : IsTorsion (R.forgetTors X) :=
  R.torsSub.incl_mem X

instance : Measured R.Tors where
  len := {
    toFun := fun X => R.deg (R.forgetTors X)
    zero := R.deg_zero
    add := fun h => R.deg_exact (R.torsSub.incl_exact h)
    nonneg := fun _ => R.deg_nonneg _
  }
  faithful := fun X h => (R.deg_eq_zero (X := R.forgetTors X)).mp h

theorem deg_forgetTors (X : R.Tors) :
    R.deg (R.forgetTors X) = len R.Tors X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
