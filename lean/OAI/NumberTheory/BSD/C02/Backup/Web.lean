module

public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
import Mathlib.Tactic.Linarith

/-!
# Row-indexed web operations
Basic metric and lattice identities for move, ten, pad and ltensor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C02.RowWeb

open HeckeWeil.AR

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
variable {R S T : Rack C} {A B D : Row I}

lemma move_move (f : S.Iso T) (b : B.Iso D)
    (e : R.Iso S) (a : A.Iso B) (x : W R A) :
    W.move f b (W.move e a x) = W.move (e.trans f) (a.trans b) x :=
  (W.move_trans e f a b x).symm

lemma move_symm_move (e : R.Iso S) (a : A.Iso B) (x : W R A) :
    W.move e.symm a.symm (W.move e a x) = x := by
  have t : a.trans a.symm = .refl _ := by
    funext i; exact Equiv.self_trans_symm (a i)
  rw [move_move, t, Rack.Iso.trans_symm, move_refl]

lemma move_move_symm (e : R.Iso S) (a : A.Iso B) (x : W S B) :
    W.move e a (W.move e.symm a.symm x) = x :=
  W.move_symm_move e.symm a.symm x

lemma move_injective (e : R.Iso S) (a : A.Iso B) :
    Function.Injective (W.move e a) :=
  Function.LeftInverse.injective (W.move_symm_move e a)

lemma move_le_move_iff (e : R.Iso S) (a : A.Iso B) (x y : W R A) :
    W.move e a x ≤ W.move e a y ↔ x ≤ y := by
  rw [← inf_eq_left, ← move_inf, (W.move_injective e a).eq_iff, inf_eq_left]

def moveOrderIso (e : R.Iso S) (a : A.Iso B) : W R A ≃o W S B where
  toFun := W.move e a
  invFun := W.move e.symm a.symm
  left_inv := W.move_symm_move e a
  right_inv := W.move_move_symm e a
  map_rel_iff' := W.move_le_move_iff e a _ _

lemma move_sup (e : R.Iso S) (a : A.Iso B) (x y : W R A) :
    W.move e a (x ⊔ y) = W.move e a x ⊔ W.move e a y :=
  (W.moveOrderIso e a).map_sup _ _

lemma size_move (e : R.Iso S) (a : A.Iso B) (x : W R A) :
    size (W.move e a x) = size x := by
  rw [size, ← W.move_zero e a, dist_move]; rfl

lemma len_affine (f : W R A → W S B)
    (d : ∀ x y, dist (f x) (f y) = dist x y)
    (s : ∀ x c, f (shift x c) = shift (f x) c) (x : W R A) :
    len (f x) = len x + len (f 0) := by
  have k := congrArg (· ^ 2) (d (shift x 1) 0)
  rw [s, dist_sq_shift, dist_sq_shift, d, rate_one, rate_one, len_zero] at k
  linarith

lemma len_move (e : R.Iso S) (a : A.Iso B) (x : W R A) :
    len (W.move e a x) = len x := by
  rw [W.len_affine _ (W.dist_move e a) (W.move_shift e a), move_zero, len_zero, add_zero]

lemma ten_inf (x : W R A) (y y' : W S B) :
    W.ten x (y ⊓ y') = W.ten x y ⊓ W.ten x y' := by
  apply W.move_injective (.swap ..) (Row.prodComm A B)
  rw [move_inf, move_swap, move_swap, move_swap, inf_ten]

lemma ten_sup (x : W R A) (y y' : W S B) :
    W.ten x (y ⊔ y') = W.ten x y ⊔ W.ten x y' := by
  apply W.move_injective (.swap ..) (Row.prodComm A B)
  rw [move_sup, move_swap, move_swap, move_swap, sup_ten]

lemma ten_shift (x : W R A) (y : W S B) (s : ℝ) :
    W.ten x (shift y s) = shift (W.ten x y) s := by
  apply W.move_injective (.swap ..) (Row.prodComm A B)
  rw [move_shift, move_swap, move_swap, shift_ten]

lemma dist_ten_l (x : W R A) (y y' : W S B) :
    dist (W.ten x y) (W.ten x y') = dist y y' := by
  rw [← W.dist_move (.swap ..) (Row.prodComm A B), move_swap, move_swap, dist_ten_r]

lemma len_ten (x : W R A) (y : W S B) :
    len (W.ten x y) = len x + len y := by
  rw [W.len_affine (fun z => W.ten z y) (fun _ _ => W.dist_ten_r ..)
      (fun _ _ => W.shift_ten ..) x,
    W.len_affine _ (W.dist_ten_l _) (W.ten_shift _), ten_zero, len_zero, add_zero]

lemma pad_zero (R : Rack C) (A : Row I) : W.pad R (0 : W 1 A) = 0 := by
  unfold pad o; rw [ten_zero, move_zero]

lemma pad_inf (R : Rack C) (x y : W 1 A) :
    W.pad R (x ⊓ y) = W.pad R x ⊓ W.pad R y := by
  unfold pad; rw [inf_ten, move_inf]

lemma pad_sup (R : Rack C) (x y : W 1 A) :
    W.pad R (x ⊔ y) = W.pad R x ⊔ W.pad R y := by
  unfold pad; rw [sup_ten, move_sup]

lemma pad_shift (R : Rack C) (x : W 1 A) (s : ℝ) :
    W.pad R (shift x s) = shift (W.pad R x) s := by
  unfold pad; rw [shift_ten, move_shift]

lemma dist_pad (R : Rack C) (x y : W 1 A) :
    dist (W.pad R x) (W.pad R y) = dist x y := by
  unfold pad; rw [dist_move, dist_ten_r]

lemma size_pad (R : Rack C) (x : W 1 A) :
    size (W.pad R x) = size x := by
  rw [size, ← W.pad_zero R A, dist_pad]; rfl

lemma len_pad (R : Rack C) (x : W 1 A) :
    len (W.pad R x) = len x := by
  unfold pad o; rw [len_move, len_ten, len_zero, add_zero]

lemma ltensor_zero (R : Rack C) (A B : Row I) :
    W.ltensor (0 : W 1 A) (0 : W R B) = 0 := by
  unfold ltensor; rw [ten_zero, move_zero]

lemma inf_ltensor (x x' : W 1 A) (y : W R B) :
    W.ltensor (x ⊓ x') y = W.ltensor x y ⊓ W.ltensor x' y := by
  unfold ltensor; rw [inf_ten, move_inf]

lemma sup_ltensor (x x' : W 1 A) (y : W R B) :
    W.ltensor (x ⊔ x') y = W.ltensor x y ⊔ W.ltensor x' y := by
  unfold ltensor; rw [sup_ten, move_sup]

lemma shift_ltensor (x : W 1 A) (s : ℝ) (y : W R B) :
    W.ltensor (shift x s) y = shift (W.ltensor x y) s := by
  unfold ltensor; rw [shift_ten, move_shift]

lemma ltensor_inf (x : W 1 A) (y y' : W R B) :
    W.ltensor x (y ⊓ y') = W.ltensor x y ⊓ W.ltensor x y' := by
  unfold ltensor; rw [ten_inf, move_inf]

lemma ltensor_sup (x : W 1 A) (y y' : W R B) :
    W.ltensor x (y ⊔ y') = W.ltensor x y ⊔ W.ltensor x y' := by
  unfold ltensor; rw [ten_sup, move_sup]

lemma ltensor_shift (x : W 1 A) (y : W R B) (s : ℝ) :
    W.ltensor x (shift y s) = shift (W.ltensor x y) s := by
  unfold ltensor; rw [ten_shift, move_shift]

lemma dist_ltensor_r (x x' : W 1 A) (y : W R B) :
    dist (W.ltensor x y) (W.ltensor x' y) = dist x x' := by
  unfold ltensor; rw [dist_move, dist_ten_r]

lemma dist_ltensor_l (x : W 1 A) (y y' : W R B) :
    dist (W.ltensor x y) (W.ltensor x y') = dist y y' := by
  unfold ltensor; rw [dist_move, dist_ten_l]

lemma len_ltensor (x : W 1 A) (y : W R B) :
    len (W.ltensor x y) = len x + len y := by
  unfold ltensor; rw [len_move, len_ten]

end OAI.NumberTheory.BSD.C02.RowWeb
