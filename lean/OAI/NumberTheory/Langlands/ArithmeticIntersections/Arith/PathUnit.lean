module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Simultaneous shifts

Use `manyPath v x` for finite families. `manyPath v x +ᵥ L` shifts a form
by those amounts. For an already finite sum over a `Finset`, can instead
use `∑ i ∈ s, (v i).path (x i)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

def Place.pathAdd (v : R.Place) : ℝ →+ R.UnitForm where
  toFun := v.path
  map_zero' := v.path_zero
  map_add' := v.path_add

@[simp] theorem Place.coe_pathAdd (v : R.Place) : ⇑v.pathAdd = v.path := rfl

theorem Bundle.form_shift (A : R.Bundle) (v : R.Place) (a : ℝ) :
    (A.shift v a).form = v.path a +ᵥ A.form := by
  rw [Form.vadd_def']
  conv_rhs =>
    rw [← Form.form_rep (v.path a)]
    change (A.form.tensor (v.lineBundle a).form).reframe _
  rw [tensor_form, reframe_form]
  rfl

variable {ι : Type*} [Finite ι] (v : ι → R.Place)

/-- Simultaneous shift of the unit. -/
def manyPath : (ι → ℝ) →+ R.UnitForm :=
  letI := Fintype.ofFinite ι
  { toFun := fun x => ∑ i, (v i).pathAdd (x i)
    map_zero' := by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
    map_add' := fun x y => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }

theorem manyPath_apply [h : Fintype ι] (x : ι → ℝ) :
    manyPath v x = ∑ i, (v i).path (x i) := by
  have e : h = Fintype.ofFinite ι := Subsingleton.elim _ _
  symm
  exact congrArg (fun _ : Fintype ι => ∑ i, (v i).path (x i)) e

theorem manyPath_mono : Monotone (manyPath v) := by
  let := Fintype.ofFinite ι
  intro _ _ h
  rw [manyPath_apply, manyPath_apply]
  exact Finset.sum_le_sum fun i _ => (v i).path_mono (h i)

theorem manyPath_single [DecidableEq ι] (i : ι) (x : ℝ) :
    manyPath v (Pi.single i x) = (v i).path x := by
  let := Fintype.ofFinite ι
  rw [manyPath_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h]
    exact (v j).path_zero
  · simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
