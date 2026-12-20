module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Raw coordinates for surface argument

`BFlag X`: three linear forms x,y,w, no common vanishing. In the basic
application all live in a line bundle H on a surface mapping finitely to P².
x cuts out the distinguished ample curve D. On D either y or w is nonvanishing.
The two corners are D∩{y=0} (where the frame transition is read) and
D∩{w=0} (where we fix memory at one point). z=y+w is a frame over a
neighborhood of both; we normalize it literally 1 there.

Markings at each corner are raw functions, regular at the corner. They are
used to distinguish the individual points; we demand interpolation
properties separately.

We allow a more general setting for the compactification across bad fibers:
a dilation in x, with x now a section of Hx, and markings sections of
H/Hx (a pullback from base).

Pullback chosen strictly.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

inductive BFlag.Side
  | Y
  | W
  deriving DecidableEq

/-- Three forms with normalized frames and markings (see file header). -/
@[ext (iff := false), pp_using_anonymous_constructor]
structure BFlag (X : Scheme.{0}) where
  Hx : X.Line
  H : X.Line
  x : X.Raw
  y : X.Raw
  w : X.Raw
  mark : BFlag.Side → ℕ → X.Raw
  reg_x : Hx.Reg x
  reg_y : H.Reg y
  reg_w : H.Reg w
  normalize_z (p : X) : IsUnit ((y + w) p) → (y + w) p = 1
  normalize_y (p : X) : ¬ IsUnit ((y + w) p) → IsUnit (y p) → y p = 1
  normalize_x (p : X) : ¬ IsUnit ((y + w) p) → ¬ IsUnit (y p) → x p = 1
  reg_mark (b i) (p : X) : IsUnit ((y + w) p) → (H / Hx).RegAt p (mark b i)

namespace BFlag

variable {X X' X'' : Scheme.{0}} (F : BFlag X)

def z : X.Raw := F.y + F.w

def axis : Side → X.Raw
  | .Y => F.y
  | .W => F.w

@[simp] theorem axis_Y : F.axis .Y = F.y := rfl
@[simp] theorem axis_W : F.axis .W = F.w := rfl

theorem reg_z : F.H.Reg F.z := F.reg_y.add F.reg_w

theorem reg_axis (b : Side) : F.H.Reg (F.axis b) := by cases b; exact F.reg_y; exact F.reg_w

variable {p : X}

theorem unit_cases (p : X) : IsUnit (F.x p) ∨ IsUnit (F.y p) ∨ IsUnit (F.w p) := by
  by_cases hz : IsUnit ((F.y + F.w) p)
  · exact .inr (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hz)
  by_cases hy : IsUnit (F.y p)
  · exact .inr (.inl hy)
  exact .inl (by rw [F.normalize_x p hz hy]; exact isUnit_one)

theorem unit_y_or_w (hx : ¬ IsUnit (F.x p)) : IsUnit (F.y p) ∨ IsUnit (F.w p) :=
  (F.unit_cases p).resolve_left hx

theorem z_one {b : Side} (hx : ¬ IsUnit (F.x p)) (hb : ¬ IsUnit (F.axis b p)) :
    F.z p = 1 := by
  apply F.normalize_z
  by_contra hz
  apply hx
  rw [F.normalize_x p hz]
  · exact isUnit_one
  cases b with
  | Y => exact hb
  | W =>
    intro hy
    rw [← add_sub_cancel_right (F.y p) (F.w p), sub_eq_add_neg] at hy
    have h := ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hy).resolve_left hz).neg
    rw [neg_neg] at h
    exact hb h

open _root_.AlgebraicGeometry.Scheme.Hom

/-- Pullback of the raw flag data. -/
def pull (f : X' ⟶ X) : BFlag X' where
  Hx := f.lineMap F.Hx
  H := f.lineMap F.H
  x := f.rawMap F.x
  y := f.rawMap F.y
  w := f.rawMap F.w
  mark b i := f.rawMap (F.mark b i)
  reg_x := F.reg_x.pull f
  reg_y := F.reg_y.pull f
  reg_w := F.reg_w.pull f
  normalize_z p := by
    rw [← map_add, rawMap_apply, isUnit_map_iff]
    intro h
    rw [F.normalize_z _ h, map_one]
  normalize_y p := by
    rw [← map_add, rawMap_apply, rawMap_apply, isUnit_map_iff, isUnit_map_iff]
    intro h h'
    rw [F.normalize_y _ h h', map_one]
  normalize_x p := by
    rw [← map_add, rawMap_apply, rawMap_apply, rawMap_apply, isUnit_map_iff, isUnit_map_iff]
    intro h h'
    rw [F.normalize_x _ h h', map_one]
  reg_mark b i p := by
    rw [← map_add, rawMap_apply, isUnit_map_iff, ← map_div]
    intro h
    exact (F.reg_mark b i _ h).pull f p

variable (f : X' ⟶ X)

@[simp] theorem pull_Hx : (F.pull f).Hx = f.lineMap F.Hx := rfl
@[simp] theorem pull_H : (F.pull f).H = f.lineMap F.H := rfl
@[simp] theorem pull_x : (F.pull f).x = f.rawMap F.x := rfl
@[simp] theorem pull_y : (F.pull f).y = f.rawMap F.y := rfl
@[simp] theorem pull_w : (F.pull f).w = f.rawMap F.w := rfl
@[simp] theorem pull_mark (b i) : (F.pull f).mark b i = f.rawMap (F.mark b i) := rfl
@[simp] theorem pull_z : (F.pull f).z = f.rawMap F.z := (map_add ..).symm
@[simp] theorem pull_axis (b : Side) : (F.pull f).axis b = f.rawMap (F.axis b) := by cases b <;> rfl

@[simp] theorem pull_id : F.pull (𝟙 X) = F := by
  apply BFlag.ext
  all_goals simp [pull]

theorem pull_comp (g : X'' ⟶ X') :
    F.pull (g ≫ f) = (F.pull f).pull g := by
  apply BFlag.ext <;> simp [pull]

end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD
