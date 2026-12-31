module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic

/-! # The through-one packet ring -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

variable {R : Type} [CommRing R] (A : Spectrum R)

/-- Elements spectrally supported through 1. We equip this with truncated
multiplication, so cutting through 1 is a ring hom. -/
def Trunc : Type := A.part .unit

namespace Trunc

variable {A}

def val (x : A.Trunc) : R := x.1

theorem val_mem (x : A.Trunc) : x.val ∈ A.part .unit := x.2

theorem below (x : A.Trunc) : A.Below 1 x.val :=
  A.below_of_mem_part x.val_mem

def mk (x : R) (h : A.Below 1 x) : A.Trunc := ⟨x, (A.mem_part_upto 1 one_pos).mpr h⟩

@[simp] theorem val_mk (x : R) (h : A.Below 1 x) : (mk x h).val = x := rfl

@[ext] theorem ext {x y : A.Trunc} (h : x.val = y.val) : x = y := Subtype.ext h

theorem val_injective : Function.Injective (val (A := A)) := fun _ _ => ext

instance : AddCommGroup A.Trunc := inferInstanceAs (AddCommGroup (A.part .unit))
instance : One A.Trunc := ⟨mk 1 (A.cut_one one_pos)⟩
instance : Mul A.Trunc := ⟨fun x y => mk (A.cut 1 (x.val * y.val)) (A.below_cut ..)⟩

variable (x y : A.Trunc)

@[simp] theorem val_zero : (0 : A.Trunc).val = 0 := rfl
@[simp] theorem val_one : (1 : A.Trunc).val = 1 := rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg : (-x).val = -x.val := rfl
@[simp] theorem val_sub : (x - y).val = x.val - y.val := rfl
theorem val_mul : (x * y).val = A.cut 1 (x.val * y.val) := rfl

instance : CommRing A.Trunc where
  mul_assoc x y z := ext (by simp only [val_mul, A.cut_cut_mul, A.cut_mul_cut, mul_assoc])
  one_mul x := ext (by rw [val_mul, val_one, one_mul, x.below.eq])
  mul_one x := ext (by rw [val_mul, val_one, mul_one, x.below.eq])
  zero_mul x := ext (by rw [val_mul, val_zero, zero_mul, map_zero])
  mul_zero x := ext (by rw [val_mul, val_zero, mul_zero, map_zero])
  left_distrib x y z := ext (by simp only [val_mul, val_add, mul_add, map_add])
  right_distrib x y z := ext (by simp only [val_mul, val_add, add_mul, map_add])
  mul_comm x y := ext (by rw [val_mul, val_mul, mul_comm])

end Trunc

/-- The through-one projection. -/
def truncate : R →+* A.Trunc where
  toFun x := Trunc.mk (A.cut 1 x) (A.below_cut ..)
  map_zero' := Trunc.ext (map_zero _)
  map_add' x y := Trunc.ext (map_add (A.cut 1) x y)
  map_one' := Trunc.ext (A.cut_one one_pos)
  map_mul' x y := Trunc.ext (A.cut_mul_cut_cut 1 x y).symm

def truncVal : A.Trunc →+ R where
  toFun := Trunc.val
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem truncVal_apply (x : A.Trunc) : A.truncVal x = x.val := rfl

@[simp] theorem val_truncate (x : R) : (A.truncate x).val = A.cut 1 x := rfl

@[simp] theorem truncate_val (x : A.Trunc) : A.truncate x.val = x := Trunc.ext x.below

theorem truncate_surjective : Function.Surjective A.truncate :=
  fun x => ⟨x.val, A.truncate_val x⟩

theorem Trunc.val_pow {A} (x : (A : Spectrum R).Trunc) (n : ℕ) :
    (x ^ n).val = A.cut 1 (x.val ^ n) := by
  rw [← A.val_truncate, map_pow, truncate_val]

theorem val_truncate_mul {x : R} (hx : A.Static x) (y : A.Trunc) :
    (A.truncate x * y).val = x * y.val := by
  rw [Trunc.val_mul, val_truncate, cut_cut_mul, hx, y.below.eq]

def onTrunc : Spectrum A.Trunc where
  cut a := {
    toFun := fun x => ⟨A.cut a x.val, A.cut_mem_part a x.val_mem⟩
    map_zero' := Trunc.ext (map_zero _)
    map_add' x y := Trunc.ext (map_add (A.cut a) x.val y.val) }
  cut_nonpos ha x := Trunc.ext (A.cut_nonpos ha x.val)
  cut_cut a b x := Trunc.ext (A.cut_cut a b x.val)
  cut_one ha := Trunc.ext (A.cut_one ha)
  mul_below_pos {a b x y} ha hb hx hy := Trunc.ext (by
    have hx' : A.Below a x.val := congrArg Trunc.val hx
    have hy' : A.Below b y.val := congrArg Trunc.val hy
    change A.cut (a + b) (x * y).val = _
    rw [Trunc.val_mul, cut_comm, (hx'.mul hy').eq])
  mul_above_nonneg {a b x y} ha hb hx hy := Trunc.ext (by
    have hx' : A.Above a x.val := congrArg Trunc.val hx
    have hy' : A.Above b y.val := congrArg Trunc.val hy
    change A.cut (a + b) (x * y).val = 0
    rw [Trunc.val_mul, cut_comm, (hx'.mul hy').eq, map_zero])

@[simp] theorem val_cut (a : ℝ) (x : A.Trunc) :
    (A.onTrunc.cut a x).val = A.cut a x.val := rfl

@[simp] theorem val_slice (I : Band) (x : A.Trunc) :
    (A.onTrunc.slice I x).val = A.slice I x.val := rfl

theorem truncate_cut (a : ℝ) (x : R) :
    A.truncate (A.cut a x) = A.onTrunc.cut a (A.truncate x) :=
  Trunc.ext (A.cut_comm 1 a x)

theorem truncate_slice (I : Band) (x : R) :
    A.truncate (A.slice I x) = A.onTrunc.slice I (A.truncate x) :=
  Trunc.ext (A.slice_cut I 1 x).symm

theorem Static.truncate {A : Spectrum R} {x : R} (hx : A.Static x) :
    A.onTrunc.Static (A.truncate x) := by
  intro a y
  apply Trunc.ext
  rw [val_cut, val_truncate_mul _ hx, hx, val_truncate_mul _ hx, val_cut]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
