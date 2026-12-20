module
public import OAI.NumberTheory.BSD.C04.Wall.Defs

/-!
# Additive maps and casts on wall exponents

Additive change of coefficient (no multiplicativity needed) is
compatible with taking weights into symmetric matrices: the
column squares are integral. Includes `WallPos.cast` from rational.
Used both to restrict scalars and to construct rational approximations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

variable {ι κ R S : Type*}

section
variable [CommRing R] [StarRing R] [TrivialStar R]
  [CommRing S] [StarRing S] [TrivialStar S]

/-- Additive change of coefficients on symmetric widths. -/
def Herm.changeAdd (f : R →+ S) : Herm ι R →+ Herm ι S where
  toFun A := A.map f (by intro x; simp)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem Herm.changeAdd_apply (f : R →+ S) (A : Herm ι R) (i j : ι) :
    A.changeAdd f i j = f (A i j) := rfl

end

namespace WallExp

section
variable [AddCommMonoid R] [AddCommMonoid S]

def changeAdd (f : R →+ S) : WallExp ι R →+ WallExp ι S :=
  Finsupp.mapRange.addMonoidHom f

theorem changeAdd_apply (f : R →+ S) (x : WallExp ι R) (w : Wall ι) :
    changeAdd f x w = f (x w) := rfl

theorem changeAdd_single (f : R →+ S) (w : Wall ι) (s : R) :
    changeAdd f (Finsupp.single w s) = Finsupp.single w (f s) :=
  Finsupp.mapRange_single (hf := map_zero f)

theorem changeAdd_pad (f : R →+ S) (e : ι ↪ κ) (x : WallExp ι R) :
    changeAdd f (pad e x) = pad e (changeAdd f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single => rw [pad_single, changeAdd_single, changeAdd_single, pad_single]
  | add x y hx hy => simp only [map_add, hx, hy]

end

section
variable [CommRing R] [StarRing R] [TrivialStar R]
  [CommRing S] [StarRing S] [TrivialStar S]

theorem _root_.OAI.NumberTheory.BSD.Herm.changeAdd_smul_sq (f : R →+ S) (w : Wall ι) (s : R) :
    Herm.changeAdd f (s • w.sq R) = f s • w.sq S := by
  cases w
  ext i j
  rw [Herm.changeAdd_apply, Herm.smul_apply, Herm.smul_apply, Wall.sq_wall, Wall.sq_wall,
    Col.sq_apply, Col.sq_apply, smul_eq_mul, smul_eq_mul, ← Int.cast_mul, ← Int.cast_mul]
  rw [mul_comm s, mul_comm (f s), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

theorem weight_changeAdd (f : R →+ S) (x : WallExp ι R) :
    weight (changeAdd f x) = Herm.changeAdd f (weight x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single =>
    rw [changeAdd_single, weight_single, weight_single, Herm.changeAdd_smul_sq]
  | add x y hx hy => simp only [map_add, hx, hy]

end

section
variable (R) [Field R] [CharZero R]

def cast : WallExp ι ℚ →+ WallExp ι R :=
  changeAdd (algebraMap ℚ R).toAddMonoidHom

@[simp] theorem cast_apply (x : WallExp ι ℚ) (w : Wall ι) :
    cast R x w = x w := rfl

@[simp] theorem cast_self (x : WallExp ι ℚ) :
    cast ℚ x = x := by ext; simp

theorem cast_injective : Function.Injective (cast R (ι := ι)) := by
  intro x y h
  ext w
  simpa using congrArg (· w) h

theorem cast_single (w : Wall ι) (s : ℚ) :
    cast R (Finsupp.single w s) = Finsupp.single w (s : R) :=
  changeAdd_single ..

theorem cast_pad (e : ι ↪ κ) (x : WallExp ι ℚ) :
    cast R (pad e x) = pad e (cast R x) :=
  changeAdd_pad ..

theorem weight_cast [StarRing R] [TrivialStar R] (x : WallExp ι ℚ) :
    weight (cast R x) = (weight x).cast R :=
  weight_changeAdd ..

end

end WallExp

variable (R) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem WallExp.cast_le_cast (x y : WallExp ι ℚ) :
    cast R x ≤ cast R y ↔ x ≤ y := forall_congr' fun _ => Rat.cast_le

theorem WallExp.cast_nonneg (x : WallExp ι ℚ) :
    0 ≤ cast R x ↔ 0 ≤ x := by simpa only [map_zero] using cast_le_cast R 0 x

namespace WallPos

def cast : WallPos ι ℚ →+ WallPos ι R where
  toFun p := ⟨WallExp.cast R p.val, (WallExp.cast_nonneg ..).mpr p.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

@[simp] theorem cast_val (p : WallPos ι ℚ) :
    (cast R p).val = WallExp.cast R p.val := rfl

@[simp] theorem cast_self (p : WallPos ι ℚ) :
    cast ℚ p = p := Subtype.ext (WallExp.cast_self _)

theorem cast_injective : Function.Injective (cast R (ι := ι)) := fun _ _ h =>
  Subtype.ext (WallExp.cast_injective R (congrArg Subtype.val h))

theorem cast_single (w : Wall ι) (s : Thick ℚ) :
    cast R (single w s) = single w (Thick.cast R s) :=
  Subtype.ext (WallExp.cast_single ..)

theorem cast_pad (e : ι ↪ κ) (p : WallPos ι ℚ) :
    cast R (pad e p) = pad e (cast R p) :=
  Subtype.ext (WallExp.cast_pad ..)

theorem weight_cast [StarRing R] [TrivialStar R] (p : WallPos ι ℚ) :
    weight (cast R p) = (weight p).cast R :=
  WallExp.weight_cast ..

theorem cast_le_cast (p q : WallPos ι ℚ) :
    cast R p ≤ cast R q ↔ p ≤ q :=
  WallExp.cast_le_cast ..

end WallPos
end OAI.NumberTheory.BSD
