module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Anchor
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Rebasing at the seats -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat

open NumberTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} (S : LMS R.B)
attribute [local instance] regular

instance : Rows (cat S) where
  Grade := Rows.Grade R.B
  Active g X := Rows.Active g X.a
  active_one := Rows.active_one
  active_mul := Rows.active_mul
  active_sum := Rows.active_sum
  dim g X := Rows.dim g X.a
  dim_pos := Rows.dim_pos
  dim_one := Rows.dim_one
  dim_mul := Rows.dim_mul
  dim_sum := Rows.dim_sum
  dim_iso h k e := Rows.dim_iso h k ((drop S).iso e)

instance : Rows.Regular (cat S) where
  subsingleton := inferInstanceAs (Subsingleton Unit)
  active {X} h := Rows.Regular.active (X := X.a) fun q => h (faithful q)

variable {S}

@[instance_reducible] def val (A : Row (cat S)) : Row R.B :=
  ⟨A.obj.a, A.grade, A.active⟩

def dropIso {A B : Row (cat S)} (e : A.Iso B) : (val A).Iso (val B) :=
  ⟨(drop S).iso e.toIsoA, Row.same _ _⟩

theorem same {A B : Row (cat S)} (_ : A.Same B) : (val A).Same (val B) :=
  Row.same _ _

variable (S)

/-- As in `OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull`. -/
def pull : LMS (cat S) where
  Pt A := S (val A)
  complete h A := S.complete h (val A)
  cat h A := S.cat h (val A)
  mass A := S.mass (val A)
  rk_zero A := S.rk_zero (val A)
  act e := S.act (dropIso e)
  sum h := S.sum (same h)
  mul := S.mul
  act_refl := S.act_refl
  act_trans e f := S.act_trans (dropIso e) (dropIso f)
  act_zero e := S.act_zero (dropIso e)
  act_sum e f h := S.act_sum (dropIso e) (dropIso f) (same h)
  act_sumAssoc h k := S.act_sumAssoc (same h) (same k)
  act_sumComm h := S.act_sumComm (same h)
  sum_zero_zero h := S.sum_zero_zero (same h)
  act_mul e f := S.act_mul (dropIso e) (dropIso f)
  act_mulAssoc := S.act_mulAssoc
  act_mulComm := S.act_mulComm
  act_oneMul := S.act_oneMul
  act_mulOne := S.act_mulOne
  act_sumMul h := S.act_sumMul (same h)
  act_mulSum h := S.act_mulSum (same h)
  mul_zero_zero A B := S.mul_zero_zero (val A) (val B)
  rk_act e := S.rk_act (dropIso e)
  act_shift e := S.act_shift (dropIso e)
  act_mono e := S.act_mono (dropIso e)
  rk_sum h := S.rk_sum (same h)
  sum_shift h := S.sum_shift (same h)
  sum_sup h := S.sum_sup (same h)
  rk_mul := S.rk_mul
  shift_mul := S.shift_mul
  mul_sup_left := S.mul_sup_left
  sum_interval h := S.sum_interval (same h)
  gap_shear := S.gap_shear

set_option backward.isDefEq.respectTransparency.types false in
def anchor : Sep.Anchor (pull S) where
  mark A := A.obj.x (val A).not_isZero
  unit := rfl
  mul _ _ := rfl
  sum {A B} _ := (sumGood ..).mark (val A).not_isZero (val B).not_isZero
  act {A B} e := by
    have h := (val A).not_isZero
    have k := (val B).not_isZero
    change B.obj.x k = S.act (dropIso e) (A.obj.x h)
    have l := (S.stable_iso _ _ (dropIso e)).mp (e.hom.2 h k)
    have r := (S.stable_iso _ _ (dropIso e).symm).mp (e.inv.2 k h)
    exact le_antisymm (by simpa [← S.act_trans] using! S.act_mono (dropIso e) r) l

def system : LMS (cat S) := (anchor S).system

variable {S}

def out {A} (x : system S A) : S (val A) := x
def put {A} (x : S (val A)) : system S A := x

theorem gap_eq {A} (x y : system S A) : gap x y = gap (out x) (out y) :=
  Sep.Anchor.at_gap (o := (anchor S).mark A) x y

instance [S.Pure] : (system S).Pure where
  centered {A} x hx := by
    let o := out (0 : system S A)
    change rk (out x) - rk o = 0 at hx
    change dist (S.mul (out x) (out x)) (S.mul o o) ^ 2 = 2 * dist (out x) o ^ 2
    rw [S.dist_mul_sq_of_pure, show rk (out x) = rk o from sub_eq_zero.mp hx]
    ring

def seat {A} (x : S A) : Row (cat S) :=
  ⟨⟨A.obj, fun _ => x⟩, A.grade, A.active⟩

variable (S)

@[instance_reducible] def enter : TFun R.B (cat S) where
  obj := plain S
  map f := ⟨f, fun _ _ => S.stable_zero_zero ..⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul X Y := iso _ _ (.refl _) fun h _ => by
    change S.act (.refl _) (S.mul (0 : S (Row.of (fst h))) (0 : S (Row.of (snd h)))) = 0
    rw [S.act_refl, S.mul_zero_zero]
  mul_nat f g := faithful ((TFun.id R.B).mul_nat f g)
  unit := .refl _
  assoc X Y Z := faithful ((TFun.id R.B).assoc X Y Z)
  braid X Y := faithful ((TFun.id R.B).braid X Y)
  lunit X := faithful ((TFun.id R.B).lunit X)
  runit X := faithful ((TFun.id R.B).runit X)

end OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat
