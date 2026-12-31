module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleAction
public import OAI.NumberTheory.Langlands.ActionA.ModFun.CylinderPP

/-!
# Cylinder tensor on a window
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)

noncomputable def redTensor : TensorPP (v.redPP a b).toRawPP :=
  (R.tether (v.window a b)).tensorPP R.bundleAction_exact

theorem redTensor_cyl (B : R.B) {A : R.B} (p : (v.redPP a b).pred A) :
    (v.redTensor a b).cyl B p =
      (tSwapRight (R.obj A) (v.window a b) (R.obj B)).hom.push
        ((tRight (R.obj B)).sub p) :=
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
