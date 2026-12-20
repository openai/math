module

public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
public import OAI.NumberTheory.BSD.C02.Assign.CoreTrays
import OAI.NumberTheory.BSD.C02.PriceSpace.More

/-!
# Raw web of the core

`W.toRowWeb` for index in Type 1. To change index, use
`W.toRowWeb.pull f`. Stack is `W.stack`, mix uses `Change.mix`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

universe v
variable {I : Type 1} {J : Type v} {K Site : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {C : Catalog Site}
variable (W : WOps a C) [WCore W]

namespace WOps

variable {R : Rack C} {A B : Row I}

@[expose] public section

/-- The core, with row permutations. -/
@[implicit_reducible]
def toRowWeb : RowWeb I C where
  Pt := W
  rate_one := WAlgebra.rate_one (W := W)
  move e p x := W.via e (W.perm p x)
  ten := W.ten
  move_refl x := by rw [W.perm_refl, WAlgebra.via_refl]
  move_trans e f p q x := by
    rw [W.perm_trans, WAlgebra.via_trans, W.via_perm e q]
  move_prod e f p q x y := by rw [W.perm_ten, WAlgebra.via_ten]
  move_swap x y := WCore.swap_ten x y
  move_assoc x y z := WAlgebra.ten_assoc x y z
  move_rightUnit x := WAlgebra.ten_unit x
  move_zero e p := by rw [W.perm_zero, WAlgebra.via_zero]
  move_inf e p x y := by rw [W.perm_inf, WAlgebra.via_inf]
  move_shift e p x s := by rw [W.perm_shift, W.via_shift]
  dist_move e p x y := by rw [WCore.dist_via]; exact WCore.dist_act ..
  ten_zero := WAlgebra.ten_zero (W := W)
  inf_ten x x' y := by exact W.inf_ten x x' y
  sup_ten x x' y := by exact W.sup_ten x x' y
  shift_ten x s y := by exact W.shift_ten x y s
  dist_ten_r x x' y := WCore.dist_ten_right x x' y

instance : W.toRowWeb.TrayData where
  stack L := fun x => W.stack L x
  mix L {_ _} g x := W.act (.mix a L _ g) x

theorem toRowWeb_reindex (p : A.Iso B) (x : W R A) :
    W.toRowWeb.reindex p x = W.perm p x :=
  WAlgebra.via_refl _

theorem toRowWeb_ltensor (x : W 1 A) (y : W R B) :
    W.toRowWeb.ltensor x y = W.via (.leftUnit R) (W.ten x y) :=
  congrArg _ (W.perm_refl _)

variable (f : I → J) {D E : Row J}

theorem pull_reindex (p : D.Iso E) (x : W.toRowWeb.pull f R D) :
    (W.toRowWeb.pull f).reindex p x = W.perm (RowWeb.pullIso f p) x :=
  W.toRowWeb_reindex (RowWeb.pullIso f p) x

theorem pull_ltensor (x : W.toRowWeb.pull f 1 D) (y : W.toRowWeb.pull f R E) :
    (W.toRowWeb.pull f).ltensor x y = W.via (.leftUnit R) (W.ten x y) :=
  W.toRowWeb_ltensor (A := D ∘ f) (B := E ∘ f) x y

end
end WOps

namespace Assign
public section

/-- Core web has the stack/mix laws and window properties. -/
class CoreAPI : Prop where
  trays {I : Type 1} {K Site : Type} [Field K] [CharZero K]
      {a : Atmos I K} [a.Air] {C : Catalog Site} {W : WOps a C} [WCore W] :
    W.toRowWeb.Trays
  windowed {I : Type 1} {K Site : Type} [Field K] [CharZero K]
      {a : Atmos I K} [a.Air] {C : Catalog Site} {W : WOps a C} [WCore W] :
    W.toRowWeb.Windowed

attribute [instance] CoreAPI.trays CoreAPI.windowed

end
end Assign

/-- Two copies as a stacked row. False is left. -/
@[expose] public def Row.duoIso (A : Row J) : Row.Iso (A+A) (RowWeb.duo.row*A) :=
  fun _ =>
    { toFun := Sum.elim (false, ·) (true, ·)
      invFun := fun
        | (false,x) => .inl x
        | (true,x) => .inr x
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨_|_,_⟩ <;> rfl }

end OAI.NumberTheory.BSD.C02
