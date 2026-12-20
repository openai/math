module

public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.Order.Hom.BoundedLattice

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

structure Rect (L M P : Type*) [ValLat L] [BoundedOrder L]
    [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P] where
  /-- Left cylinder. -/
  left : BoundedLatticeHom L P
  /-- Right cylinder. -/
  right : BoundedLatticeHom M P
  /-- Rectangle = intersection of the two cylinders. Separate field to
  allow this to be literally a tensor product. -/
  box : L → M → P := fun x y => left x ⊓ right y
  box_eq_inf (x y) : box x y = left x ⊓ right y := by intros; rfl
  len_box (x y) : len (box x y) = len x * len y
  len_bot_left : len (⊥ : L) = 0
  len_bot_right : len (⊥ : M) = 0

namespace Rect

variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]
  (R : Rect L M P)

/-- Cross = join of cylinders. -/
def cross (x : L) (y : M) : P := R.left x ⊔ R.right y

attribute [simp] len_box

@[ext (iff := false)] theorem ext {R S : Rect L M P}
    (hl : R.left = S.left) (hr : R.right = S.right) : R = S := by
  have hb : R.box = S.box := by
    funext x y
    rw [box_eq_inf, box_eq_inf, hl, hr]
  cases R; cases S
  cases hl; cases hr; cases hb
  rfl

/-- Swap the inputs of a rectangle law. -/
def swap : Rect M L P where
  left := R.right
  right := R.left
  box y x := R.box x y
  box_eq_inf _ _ := (R.box_eq_inf ..).trans (inf_comm ..)
  len_box _ _ := (R.len_box ..).trans (mul_comm ..)
  len_bot_left := R.len_bot_right
  len_bot_right := R.len_bot_left

@[simp] theorem swap_swap : R.swap.swap = R := rfl
@[simp] theorem swap_left : R.swap.left = R.right := rfl
@[simp] theorem swap_right : R.swap.right = R.left := rfl
@[simp] theorem swap_box (y x) : R.swap.box y x = R.box x y := rfl
@[simp] theorem swap_cross (y x) : R.swap.cross y x = R.cross x y := sup_comm ..

theorem cross_eq_sup (x y) : R.cross x y = R.left x ⊔ R.right y := rfl

theorem box_le_left (x y) : R.box x y ≤ R.left x :=
  (R.box_eq_inf ..).le.trans inf_le_left

theorem box_le_right (x y) : R.box x y ≤ R.right y :=
  (R.box_eq_inf ..).le.trans inf_le_right

theorem left_le_cross (x y) : R.left x ≤ R.cross x y := le_sup_left
theorem right_le_cross (x y) : R.right y ≤ R.cross x y := le_sup_right

@[simp] theorem box_bot_right (x) : R.box x ⊥ = ⊥ := by simp [box_eq_inf]
@[simp] theorem box_bot_left (y) : R.box ⊥ y = ⊥ := by simp [box_eq_inf]
@[simp] theorem box_top_right (x) : R.box x ⊤ = R.left x := by simp [box_eq_inf]
@[simp] theorem box_top_left (y) : R.box ⊤ y = R.right y := by simp [box_eq_inf]

@[simp] theorem cross_top_right (x) : R.cross x ⊤ = ⊤ := by simp [cross]
@[simp] theorem cross_top_left (y) : R.cross ⊤ y = ⊤ := by simp [cross]
@[simp] theorem cross_bot_right (x) : R.cross x ⊥ = R.left x := by simp [cross]
@[simp] theorem cross_bot_left (y) : R.cross ⊥ y = R.right y := by simp [cross]

theorem left_mono : Monotone R.left := OrderHomClass.mono _
theorem right_mono : Monotone R.right := OrderHomClass.mono _

theorem box_mono {x x' : L} {y y' : M} (hx : x ≤ x') (hy : y ≤ y') :
    R.box x y ≤ R.box x' y' := by
  rw [box_eq_inf, box_eq_inf]
  exact inf_le_inf (R.left_mono hx) (R.right_mono hy)

theorem cross_mono {x x' : L} {y y' : M} (hx : x ≤ x') (hy : y ≤ y') :
    R.cross x y ≤ R.cross x' y' :=
  sup_le_sup (R.left_mono hx) (R.right_mono hy)

theorem box_inf (x x' y y') :
    R.box (x ⊓ x') (y ⊓ y') = R.box x y ⊓ R.box x' y' := by
  simp only [box_eq_inf, map_inf]; ac_rfl

theorem cross_sup (x x' y y') :
    R.cross (x ⊔ x') (y ⊔ y') = R.cross x y ⊔ R.cross x' y' := by
  simp only [cross, map_sup]; ac_rfl

theorem box_inf_left (x x' y) :
    R.box (x ⊓ x') y = R.box x y ⊓ R.box x' y := by simpa using R.box_inf x x' y y

theorem box_inf_right (x y y') :
    R.box x (y ⊓ y') = R.box x y ⊓ R.box x y' := by simpa using R.box_inf x x y y'

theorem cross_sup_left (x x' y) :
    R.cross (x ⊔ x') y = R.cross x y ⊔ R.cross x' y := by simpa using R.cross_sup x x' y y

theorem cross_sup_right (x y y') :
    R.cross x (y ⊔ y') = R.cross x y ⊔ R.cross x y' := by simpa using R.cross_sup x x y y'

theorem left_inf_box (x x' y) :
    R.left x ⊓ R.box x' y = R.box (x ⊓ x') y := by
  simpa using (R.box_inf x x' ⊤ y).symm

theorem right_inf_box (y x y') :
    R.right y ⊓ R.box x y' = R.box x (y ⊓ y') := R.swap.left_inf_box ..

theorem left_sup_cross (x x' y) :
    R.left x ⊔ R.cross x' y = R.cross (x ⊔ x') y := by
  simpa using (R.cross_sup x x' ⊥ y).symm

theorem right_sup_cross (y x y') :
    R.right y ⊔ R.cross x y' = R.cross x (y ⊔ y') := by
  simpa using (R.cross_sup ⊥ x y y').symm

@[simp] theorem len_left (x) : len (R.left x) = len x * len (⊤ : M) := by
  rw [← R.box_top_right, len_box]

@[simp] theorem len_right (y) : len (R.right y) = len (⊤ : L) * len y := by
  rw [← R.box_top_left, len_box]

include R in
theorem len_bot : len (⊥ : P) = 0 := by
  rw [← map_bot R.left, len_left, R.len_bot_left, zero_mul]

include R in
theorem len_top : len (⊤ : P) = len (⊤ : L) * len (⊤ : M) := by
  rw [← map_top R.left, len_left]

theorem len_cross (x y) :
    len (R.cross x y) = len x * len (⊤ : M) + len (⊤ : L) * len y - len x * len y := by
  rw [cross, ← len_left R, ← len_right R, ← len_val,
    ← len_box R, box_eq_inf]
  ring

theorem codim_cross (x y) :
    len (⊤ : P) - len (R.cross x y) =
      (len (⊤ : L) - len x) * (len (⊤ : M) - len y) := by
  rw [R.len_top, len_cross]
  ring

theorem gap_box_left (x x' y) :
    gap (R.box x y) (R.box x' y) = gap x x' * len y := by
  rw [gap_eq, gap_eq, ← box_inf_left, len_box, len_box, sub_mul]

theorem gap_box_right (x y y') :
    gap (R.box x y) (R.box x y') = len x * gap y y' :=
  (R.swap.gap_box_left ..).trans (mul_comm ..)

@[simp] theorem gap_left (x x') : gap (R.left x) (R.left x') = gap x x' * len (⊤ : M) := by
  simpa using R.gap_box_left x x' ⊤

@[simp] theorem gap_right (y y') : gap (R.right y) (R.right y') = len (⊤ : L) * gap y y' := by
  simpa using R.gap_box_right ⊤ y y'

@[simp] theorem d1_left (x x') : d1 (R.left x) (R.left x') = d1 x x' * len (⊤ : M) := by
  simp [d1, add_mul]

@[simp] theorem d1_right (y y') : d1 (R.right y) (R.right y') = len (⊤ : L) * d1 y y' := by
  simp [d1, mul_add]

theorem gap_cross_left (x x' y) :
    gap (R.cross x y) (R.cross x' y) = gap x x' * (len (⊤ : M) - len y) := by
  rw [gap_eq_sup, ← cross_sup_left, gap_eq_sup, len_cross, len_cross]
  ring

theorem gap_cross_right (x y y') :
    gap (R.cross x y) (R.cross x y') = (len (⊤ : L) - len x) * gap y y' := by
  rw [gap_eq_sup, ← cross_sup_right, gap_eq_sup, len_cross, len_cross]
  ring

private theorem len_inf' {A : Type*} [ValLat A] (x y : A) :
    len (x ⊓ y) = len x + len y - len (x ⊔ y) := by
  rw [← len_val]; ring

private theorem len_sup' {A : Type*} [ValLat A] (x y : A) :
    len (x ⊔ y) = len x + len y - len (x ⊓ y) := by
  rw [← len_val]; ring

section Strict
variable [Strict P]

theorem box_sup_left (x x' y) :
    R.box (x ⊔ x') y = R.box x y ⊔ R.box x' y := by
  refine (eq_of_len_eq
    (sup_le (R.box_mono le_sup_left le_rfl) (R.box_mono le_sup_right le_rfl)) ?_).symm
  rw [len_sup', ← box_inf_left]
  simp only [len_box]
  rw [len_sup']
  ring

theorem box_sup_right (x y y') :
    R.box x (y ⊔ y') = R.box x y ⊔ R.box x y' :=
  R.swap.box_sup_left ..

theorem cross_inf_left (x x' y) :
    R.cross (x ⊓ x') y = R.cross x y ⊓ R.cross x' y := by
  refine eq_of_len_eq
    (le_inf (R.cross_mono inf_le_left le_rfl) (R.cross_mono inf_le_right le_rfl)) ?_
  rw [len_inf', ← cross_sup_left]
  simp only [len_cross]
  rw [len_inf']
  ring

theorem cross_inf_right (x y y') :
    R.cross x (y ⊓ y') = R.cross x y ⊓ R.cross x y' := by
  simpa using R.swap.cross_inf_left y y' x

theorem cross_inf_left_cyl (a b x) :
    R.cross a b ⊓ R.left x = R.left (x ⊓ a) ⊔ R.box x b := by
  calc
    _ = R.cross (x ⊓ a) b ⊓ R.left x := by
      rw [cross_inf_left, inf_comm (R.cross x b), inf_assoc,
        inf_eq_right.mpr (R.left_le_cross ..)]
    _ = _ := by
      rw [cross, sup_inf_assoc_of_le _ (R.left_mono inf_le_left), box_eq_inf,
        inf_comm (R.right _)]

theorem cross_inf_right_cyl (a b y) :
    R.cross a b ⊓ R.right y = R.right (y ⊓ b) ⊔ R.box a y := by
  simpa using R.swap.cross_inf_left_cyl b a y

theorem box_inf_cross (x y a b) :
    R.box x y ⊓ R.cross a b = R.box (x ⊓ a) y ⊔ R.box x (y ⊓ b) := by
  calc
    _ = R.box x y ⊓ R.cross a (y ⊓ b) := by
      rw [cross_inf_right, ← inf_assoc, inf_eq_left.mpr
        ((R.box_le_right ..).trans (R.right_le_cross ..))]
    _ = (R.left (x ⊓ a) ⊔ R.box x (y ⊓ b)) ⊓ R.right y := by
      rw [box_eq_inf, inf_comm _ (R.cross _ _), ← inf_assoc, cross_inf_left_cyl]
    _ = _ := by
      rw [sup_comm,
        sup_inf_assoc_of_le _ ((R.box_le_right ..).trans (R.right_mono inf_le_left)),
        ← box_eq_inf, sup_comm]

@[simp] theorem gap_box_cross (x y a b) :
    gap (R.box x y) (R.cross a b) = gap x a * gap y b := by
  rw [gap_eq, box_inf_cross, len_sup', ← box_inf,
    inf_eq_left.mpr inf_le_left, inf_eq_right.mpr inf_le_left]
  simp only [gap_eq, len_box]
  ring

theorem cross_sup_box (a b x y) :
    R.cross a b ⊔ R.box x y = R.cross (a ⊔ x) b ⊓ R.cross a (b ⊔ y) := by
  refine eq_of_len_eq (sup_le
    (le_inf (R.cross_mono le_sup_left le_rfl) (R.cross_mono le_rfl le_sup_left))
    (le_inf
      ((R.box_le_left ..).trans ((R.left_mono le_sup_right).trans (R.left_le_cross ..)))
      ((R.box_le_right ..).trans ((R.right_mono le_sup_right).trans (R.right_le_cross ..)))))
    ?_
  rw [sup_comm (R.cross _ _), ← sub_eq_zero, ← sub_sub_sub_cancel_right
    (len (R.box _ _ ⊔ _)) _ (len (R.cross a b)), ← gap_eq_sup, gap_box_cross,
    len_inf', ← cross_sup,
    sup_eq_left.mpr le_sup_left, sup_eq_right.mpr le_sup_left]
  simp only [len_cross, gap_eq_sup]
  rw [sup_comm x a, sup_comm y b]
  ring

end Strict

end Rect
end OAI.NumberTheory.BSD
