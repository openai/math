module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.AFExact

/-!
# Action of bundles on the arithmetic category
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable (R : Arith)

/-- Right action of bundles by tensoring. -/
@[instance_reducible] def bundleAction : ActionA R.C R.B where
  toBiAF := (tensorBi R.C).pre (AF.id R.C) R.obj
  assoc X A B := tAssoc X (R.obj A) (R.obj B)
  assoc_nat f g h := tAssoc_nat f (R.obj.map g) (R.obj.map h)
  unit := tRUnit
  unit_nat := tRUnit_nat

theorem bundleAction_coherent : R.bundleAction.Coherent where
  pentagon X A B C := tPentagon X (R.obj A) (R.obj B) (R.obj C)
  triangle X A := tTriangle X (R.obj A)

theorem bundleAction_exact (A : R.B) : (R.bundleAction.right A).Exact := by
  change (tRight (R.obj A)).Exact
  exact (R.exact_left' (R.obj A) (Bundle.isBundle A).detectInto).of_iso
    ⟨tBraid _, fun _ => tBraid_nat ..⟩

/-- Tensor a bundle on the right by a fixed coherent object. -/
@[instance_reducible] def tether (W : R.C) :
    (ActionA.regular R.B).ModFun R.bundleAction where
  toAF := R.obj.seq (tRight W)
  move A B := tSwapRight (R.obj A) W (R.obj B)
  natural f g := tSwapRight_nat (R.obj.map f) (aid W) (R.obj.map g)
  assoc A B C := tSwapRight_mul (R.obj A) W (R.obj B) (R.obj C)
  unit A := tSwapRight_unit (R.obj A) W

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
