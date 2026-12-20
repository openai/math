module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlagEq
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Flag cylinders
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
variable (X Y : C.Ob)

theorem scale_tensorRight [Y.FlatCylinder] : Y.tensorRight.ScaleLen Y.rk where
  nonneg := Y.rk_nonneg
  len_cut _ u := (Cut.len_mul u le_rfl).trans (mul_comm ..)

theorem scale_tensorLeft [X.FlatCylinder] : X.tensorLeft.ScaleLen X.rk where
  nonneg := X.rk_nonneg
  len_cut _ u := Cut.len_mul le_rfl u

variable [C.Complete]

theorem via_lFlag : ViaEmbed Y.rk (· * Y.full) (X.lFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact Y.scale_tensorRight.via_flag (X := X) trivial

theorem via_rFlag : ViaEmbed X.rk (X.full * ·) (X.rFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact X.scale_tensorLeft.via_flag (X := Y) trivial

theorem atCut_lFlag (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := (X.via_lFlag Y).cut ..

theorem atCut_rFlag (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := (X.via_rFlag Y).cut ..


@[simp] theorem tensorFlag_zero (x : X.Flag) :
    X.tensorFlag Y x 0 = X.lFlag Y x := by
  rw [tensorFlag, (X.via_rFlag Y).map_zero, cadd_zero]

@[simp] theorem zero_tensorFlag (y : Y.Flag) :
    X.tensorFlag Y 0 y = X.rFlag Y y := by
  rw [tensorFlag, (X.via_lFlag Y).map_zero, zero_cadd]

omit [C.ProductLength] in
theorem link_tensorRight_flagTo [Y.FlatCylinder] (x : X.Flag) :
    (Y.tensorRight.link X).flagTo (X * Y) x = X.lFlag Y x :=
  Y.tensorRight.link_flagTo trivial x

omit [C.ProductLength] in
theorem link_tensorLeft_flagTo [X.FlatCylinder] (y : Y.Flag) :
    (X.tensorLeft.link Y).flagTo (X * Y) y = X.rFlag Y y :=
  X.tensorLeft.link_flagTo trivial y


end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
