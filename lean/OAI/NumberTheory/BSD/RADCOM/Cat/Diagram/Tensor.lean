module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Tensoring a diagram by an object
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr

variable {C : Sheet} [C.Tensor] {N : Net} {X Y : C.Table N} {A B : C.Ob}
    {f : N.V → C.Arr}

@[simp] theorem right_one (X : C.Table N) : X.right 1 = X := by
  apply ext_obj
  · intro; rw [obj_right, mul_one]
  · intro; rw [arr_right, id_one, mul_one]

theorem Valid.right (hx : X.Valid) (A : C.Ob) : (X.right A).Valid :=
  fun e => (hx e).mul (by wt)

theorem IsHom.right (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {g : C.Arr} (hg : g :ₒ A ⟶ B) :
    (X.right A).IsHom (Y.right B) fun i => f i * g where
  on i := (hf.on i).mul hg
  comm e := by
    have := hf.on
    rwₒ [arr_right, arr_right, ← comp_mul_comp, ← comp_mul_comp, hf.comm, comp_id, id_comp]

theorem IsCut.right [C.Rectangle] {U : N.V → C.Cut}
    (hu : X.IsCut U) (hx : X.Valid) {W} (hw : W ≤ A.full) :
    (X.right A).IsCut fun i => U i * W where
  le i := Cut.mul_le_full (hu.le i) hw
  stable e := by
    have := hu.le
    rwₒ [arr_right, map_mul_id]
    exact mul_le_mul' (hu.stable e) le_rfl

@[simp] theorem left_one (X : C.Table N) : X.left 1 = X := by
  apply ext_obj
  · intro; rw [obj_left, one_mul]
  · intro; rw [arr_left, id_one, one_mul]

theorem Valid.left (hx : X.Valid) (A : C.Ob) : (X.left A).Valid :=
  fun e => On.mul (by wt) (hx e)

theorem IsHom.left (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {g : C.Arr} (hg : g :ₒ A ⟶ B) :
    (X.left A).IsHom (Y.left B) fun i => g * f i where
  on i := hg.mul (hf.on i)
  comm e := by
    have := hf.on
    rwₒ [arr_left, arr_left, ← comp_mul_comp, ← comp_mul_comp, hf.comm, comp_id, id_comp]

theorem IsCut.left [C.Rectangle] {U : N.V → C.Cut}
    (hu : X.IsCut U) (hx : X.Valid) {W} (hw : W ≤ A.full) :
    (X.left A).IsCut fun i => W * U i where
  le i := Cut.mul_le_full hw (hu.le i)
  stable e := by
    have := hu.le
    rwₒ [arr_left, map_id_mul]
    exact mul_le_mul' le_rfl (hu.stable e)

theorem right_right (X : C.Table N) (A B : C.Ob) :
    (X.right A).right B = X.right (A * B) := by
  apply ext_obj <;> simp only [obj_right, arr_right, id_mul, mul_assoc, implies_true]

theorem left_left (X : C.Table N) (A B : C.Ob) :
    (X.left A).left B = X.left (B * A) := by
  apply ext_obj <;> simp only [obj_left, arr_left, id_mul, mul_assoc, implies_true]

theorem left_right (X : C.Table N) (A B : C.Ob) :
    (X.left A).right B = (X.right B).left A := by
  apply ext_obj <;>
    simp only [obj_left, arr_left, obj_right, arr_right, mul_assoc, implies_true]

theorem Valid.swapRight (hx : X.Valid) (A : C.Ob) :
    (X.right A).IsHom (X.left A) fun i => (X.obj i).swap A where
  on i := swap_on ..
  comm e := swap_nat_on (hx e) (by wt)

theorem Valid.swapLeft (hx : X.Valid) (A : C.Ob) :
    (X.left A).IsHom (X.right A) fun i => A.swap (X.obj i) where
  on i := swap_on ..
  comm e := swap_nat_on (by wt) (hx e)

theorem Valid.right_eq_left (hx : X.Valid) (h : ∀ i, (X.obj i).Apart A) :
    X.right A = X.left A := by
  apply ext_of_id (hx.right A) (hx.left A)
  simpa only [obj_right, fun i => (h i).swap] using hx.swapRight A

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
