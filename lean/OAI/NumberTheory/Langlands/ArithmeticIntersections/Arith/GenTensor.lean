module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.NumberTheory.Langlands.TensorPP.PPPull
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Generic-fiber tensor cylinder -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith)

/-- Tensor cylinders on bundles, on generic fibers. -/
def genTensor : TensorPP R.gen.pp.toRawPP :=
  (TensorPP.ofCategory R.G).pull R.genT

theorem genTensor_cyl (Y : R.B) {X : R.B} (p : R.gen.pp.pred X) :
    R.genTensor.cyl Y p = (tRight (R.gen Y)).sub p := by
  exact Mor.aid_push _

theorem genTensor_lcyl (X : R.B) {Y : R.B} (q : R.gen.pp.pred Y) :
    R.genTensor.lcyl X q = (tLeft (R.gen X)).sub q := by
  rw [TensorPP.lcyl, genTensor_cyl]
  have hb : R.gen.map (tBraid Y X).hom = (tBraid (R.gen Y) (R.gen X)).hom :=
    Bundle.map_tBraid_hom Y X
  change (R.gen.map _).push _ = _
  rw [hb, ← Sb.tensor_top, ← Sb.top_tensor]
  exact Sb.braid_push_tensor (X := R.gen Y) (Y := R.gen X) q ⊤

theorem genTensor_rect {X Y : R.B} (p : R.gen.pp.pred X) (q : R.gen.pp.pred Y) :
    R.genTensor.rect p q = Sb.tensor p q := by
  rewrite [TensorPP.rect, genTensor_cyl, genTensor_lcyl, Sb.tensor_eq_inf]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
