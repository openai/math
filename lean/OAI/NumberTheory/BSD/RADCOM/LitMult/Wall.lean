module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Coord

/-!
# Literal walls and pencils

Naming:

* `normScale E : ℕ`, supported away from good primes.
* `wallCost E : ℝ`, allowed arch cost per unit depth.
* `theta E A` scaled origin section on E.
* `wall E a v P r`, depth r wall at P along v, color a.
* `d.pencil E i : Bool → E.world.Fn` along E-axis i.
* `d.form E i a` linear form, label a.
* `d.ell E i a r`, depth r literal multiplier.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory AG.Space

namespace Curve

def projE (E : Curve) (i : ℕ) : E.world ⟶ E.X KB :=
  E.axisAt KB .E color i

end Curve
namespace LitMult

section
variable (E : Curve)

/-! ## Normalization -/

structure Scale where
  N : ℕ
  c : ℝ
  pos : 0 < N
  nonneg : 0 ≤ c
  coprime (p : Nat.Primes) : E.Good p → ¬ p.val ∣ N

instance : Inhabited (Scale E) :=
  ⟨1,0,one_pos,le_rfl, fun p _ h => p.prop.ne_one (Nat.eq_one_of_dvd_one h)⟩

structure Proper (s : Scale E) : Prop where
  theta : (E.theta KB).Nice ((s.N : KB) • E.sz KB) s.c
  num (d : Coord) : (d.deg • E.theta KB).Nice ((s.N : KB)^d.deg • d.num E KB) s.c

def normChoice : Scale E := Classical.epsilon (Proper E)
def normScale : ℕ := (normChoice E).N
def wallCost : ℝ := max (normChoice E).c (normChoice .aux).c


lemma normScale_pos : 0 < normScale E := (normChoice E).pos

lemma normScale_good {p} (hp : E.Good p) : ¬ p.val ∣ normScale E :=
  (normChoice E).coprime _ hp

lemma wallCost_nonneg : 0 ≤ wallCost E :=
  (normChoice E).nonneg.trans (le_max_left ..)

lemma wallCost_ge : (normChoice E).c ≤ wallCost E := le_max_left ..

lemma wallCost_le (a : Color) : wallCost (a.curve E) ≤ wallCost E := by
  cases a <;> simp [wallCost]

/-! ## Wall -/

def theta (A : Type) [CommRing A] : (E.X A).Fn := (normScale E : A) • E.sz A

/-- Unary wall section of degree n. Use P torsion, order² dividing n. -/
def wallSection (P : E.Point KB) (n : ℕ) : (E.X KB).Fn :=
  E.thetaDeck n (-(E.points KB P)) (theta E KB ^ n)

/-- Rigidified row pull of a degree n section. Use n even. -/
def rowPull (a : Color) (v : QRow ℕ) (n : ℕ) :
    ((a.curve E).X KB).Fn →ₗ[KB] E.world.Fn :=
  (n • (a.curve E).theta KB).cpull (E.row kbI a color v) (E.wLine (n • v.sq)) 0

/-- A literal wall. Use P torsion, v integral of color a. -/
def wall (a : Color) (v : QRow ℕ) (P : (a.curve E).Point KB) (r : ℚ) : LitMult E :=
  fun D => rowPull E a v (k r D) (wallSection (a.curve E) P (k r D))


/-! ## Denominator -/

open scoped Classical in
def denom : Option KB → ℕ
  | none => 1
  | some x => if x = 0 then 1 else (Abs.exists_le_kCost x).choose

@[simp] lemma denom_none : denom none = 1 := rfl
@[simp] lemma denom_zero : denom (some 0) = 1 := ite_eq_left rfl

lemma denom_pos : ∀ a, 0 < denom a
  | none => one_pos
  | some x => by
    rw [denom]
    split
    · exact one_pos
    · exact (Abs.exists_le_kCost x).choose_spec.1

lemma denom_ne (a) : (denom a : KB) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos a).ne'

lemma abs_le_denom (x : KB) {r} (v : Abs r) :
    v.abs x ≤ kCost r (denom (some x)) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [denom, ite_eq_right hx]
  exact (Abs.exists_le_kCost x).choose_spec.2 _ v

lemma abs_denom_mul (x : KB) {p} (v : Abs (some p)) :
    v.abs (denom (some x) * x) ≤ 1 := by
  rw [map_mul, mul_comm, ← le_div_iff₀ (v.abs.pos (denom_ne _)), one_div, ← v.kCost_eq]
  exact abs_le_denom _ _


/-! ## Pencils -/

/-- Coordinate label for pencil member 0 or 1. -/
def basic : Bool → Option KB
  | false => none
  | true => some 0

@[simp] lemma basic_false : basic false = none := rfl
@[simp] lemma basic_true : basic true = some 0 := rfl
@[simp] lemma denom_basic (b) : denom (basic b) = 1 := by cases b <;> simp

/-- Cost bound for both pencils. -/
def pencilCost : ℝ := 3 * wallCost E + 3

/-- Cost for a label. -/
def labelCost (a : Option KB) : ℝ := 3 * wallCost E + (1 + 2 * denom a)

@[simp] lemma labelCost_basic (b) : labelCost E (basic b) = pencilCost E := by
  rw [labelCost, pencilCost, denom_basic]; norm_num

lemma pencilCost_nonneg : 0 ≤ pencilCost E := by
  have := wallCost_nonneg E
  unfold pencilCost; positivity

lemma labelCost_nonneg (a) : 0 ≤ labelCost E a := by
  have := wallCost_nonneg E
  unfold labelCost; positivity

end
namespace Coord

def factor (d : Coord) (E : Curve) (a : Option KB) : KB :=
  (normScale E : KB)^d.deg * denom a

def un (d : Coord) (E : Curve) (a : Option KB) : (E.X KB).Fn :=
  d.factor E a • d.lin E a

def form (d : Coord) (E : Curve) (i : ℕ) (a : Option KB) : E.world.Fn :=
  (E.projE i).comap (d.un E a)


def pencil (d : Coord) (E : Curve) (i : ℕ) (b : Bool) : E.world.Fn :=
  d.form E i (basic b)

def ell (d : Coord) (E : Curve) (i : ℕ) (a : Option KB) (r : ℚ) : LitMult E :=
  bake (d.form E i a) r

def baseWidth (d : Coord) (i : ℕ) : HMat ℕ :=
  d.deg • (QMat.unitRow i).sq

def width (d : Coord) (i : ℕ) (r : ℚ) : HMat ℕ :=
  (d.deg * r) • (QMat.unitRow i).sq

variable (d : Coord) (E : Curve) (i : ℕ)

lemma factor_ne (a) : d.factor E a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (normScale_pos E).ne')) (denom_ne _)

lemma un_none : d.un E none = theta E KB ^ d.deg := by
  simp [un, factor, theta, den, smul_pow]

lemma un_zero : d.un E (some 0) = (normScale E : KB)^d.deg • d.num E KB := by
  simp [un, factor]

lemma un_some (x) :
    d.un E (some x) =
      (denom (some x) : KB) • (d.un E (some 0) - x • d.un E none) := by
  rw [un_zero]
  simp only [un, lin_some, factor, denom_none, lin_none, Nat.cast_one, mul_one, smul_sub]
  rw [smul_comm x, mul_comm _ (denom (some x) : KB), mul_smul, mul_smul]


lemma form_none : d.form E i none = d.pencil E i false := rfl
lemma form_zero : d.form E i (some 0) = d.pencil E i true := rfl

lemma form_some (x) :
    d.form E i (some x) =
      (denom (some x) : KB) • (d.pencil E i true - x • d.pencil E i false) := by
  rw [form, un_some, map_smul, map_sub, map_smul]
  rfl

lemma pencil_false :
    d.pencil E i false = ((E.projE i).comap (theta E KB)) ^ d.deg := by
  rw [← form_none, form, un_none, map_pow]

lemma ell_apply (a r D) : d.ell E i a r D = d.form E i a ^ k r D := rfl

lemma width_eq (r) : d.width i r = r • d.baseWidth i := by
  rw [width, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, baseWidth]

end Coord
end LitMult
end OAI.NumberTheory.BSD.RADCOM
