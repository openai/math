module
public import OAI.NumberTheory.BSD.AG.Stage.DT
public import OAI.NumberTheory.BSD.AuxCurve
public import OAI.NumberTheory.BSD.AG.Widths.Axis
public import OAI.NumberTheory.BSD.AG.Stage.Product
public import Mathlib.Data.PNat.Basic

/-!
# Marked powers and stages

`power E t J` is a product indexed by the finite scope `J`. Each factor
is either a curve or its all-denominator division tower. The color of the
axis chooses the curve (main `E` or auxiliary); division is determined by
the axis if `t` and is always off if `¬ t`.

`stage E A t J` is this product over the affine base of `A`. We give its
coordinate and transition maps. The file `Stage.Sub` will introduce
general matrix substitutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)

/-- Curve used on axes of the given color. -/
@[implicit_reducible]
def Color.geo (c : Color) (E : Geo) : Geo :=
  match c with
  | .E => E
  | .M => auxCurve

@[simp] theorem Color.geo_E (E : Geo) : Color.E.geo E = E := rfl
@[simp] theorem Color.geo_M (E : Geo) : Color.M.geo E = auxCurve := rfl

namespace AG

theorem Smooth.aux (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    Smooth auxCurve A := by
  have h6 : IsUnit (6 : A) := isUnit_of_mul_isUnit_left (Smooth.isUnit (E := E))
  have h2 : IsUnit (2 : A) :=
    isUnit_of_mul_isUnit_left (show IsUnit ((2:A) * 3) from (by norm_num; exact h6))
  constructor
  rw [auxCurve_a, auxCurve_b]
  push_cast
  rw [show (4:A) * (-1)^3 + 27 * 0^2 = -(2 * 2) by ring]
  exact h6.mul (h2.mul h2).neg

theorem Smooth.color (E : Geo) (A : Type) [CommRing A] [Smooth E A] (c : Color) :
    Smooth (c.geo E) A := by
  cases c
  · exact ‹Smooth E A›
  · exact Smooth.aux E A

variable {R : LR}

/-- Instance-transparent division flag for use in dependent types. -/
@[implicit_reducible]
def mode (t : Bool) (i : Axis) : Bool :=
  match t with
  | false => false
  | true => i.div

theorem mode_eq (t : Bool) (i : Axis) : mode t i = i.isDiv t := by cases t <;> rfl
@[simp] theorem mode_false (i : Axis) : mode false i = false := rfl
@[simp] theorem mode_true (i : Axis) : mode true i = i.div := rfl

/-- The marked power. -/
@[implicit_reducible]
def power (E : Geo) (t : Bool) (J : Scope) : Space :=
  Space.pi fun i : ↥J => cell (i.val.color.geo E) (mode t i.val)

namespace power

instance (E : Geo) (t : Bool) (J : Scope) : AddSpace (power E t J) :=
  inferInstanceAs (AddSpace (Space.pi _))

variable (E : Geo)

/-- Get a factor (zero outside the scope). -/
def get (t : Bool) (J : Scope) (i : Axis) :
    Hom (power E t J) (cell (i.color.geo E) (mode t i)) :=
  if hi : i ∈ J then Hom.proj _ (⟨i, hi⟩ : ↥J) else 0

def coordQ (t : Bool) (J : Scope) (i : Axis) (q : ℚ) :
    Hom (power E t J) (Curve (i.color.geo E)) :=
  (cell.evalQ _ _ q).comp (get E t J i)

def coord (t : Bool) (J : Scope) (i : Axis) :
    Hom (power E t J) (Curve (i.color.geo E)) :=
  coordQ E t J i 1

def resize (t : Bool) (I J : Scope) : Hom (power E t I) (power E t J) :=
  Hom.pi fun i => get E t I i.val

/-- From the tower to level d (on divided factors, evaluate at 1/d). -/
def proj (J : Scope) (d : ℕ+) : Hom (power E true J) (power E false J) :=
  Hom.pi fun i => coordQ E true J i.val (if i.val.div then (d:ℚ)⁻¹ else 1)

/-- Step between levels (scale divided factors by d). -/
def step (J : Scope) (d : ℕ+) : Hom (power E false J) (power E false J) :=
  Hom.pi fun i => (if i.val.div then (d:ℕ) else 1) • get E false J i.val

variable {E} {t : Bool} {J : Scope} {i : Axis}

theorem get_apply (x : power E t J R) (hi : i ∈ J) :
    get E t J i x = x ⟨i, hi⟩ := by
  rw [get, dite_eq_left hi]
  rfl

theorem ext {x y : power E t J R}
    (h : ∀ i ∈ J, ∀ q, coordQ E t J i q x = coordQ E t J i q y) : x = y := by
  funext i
  apply cell.ext
  intro q
  simpa only [coordQ, Hom.comp_apply, get_apply _ i.property] using h i.val i.property q

theorem coord_false_apply (x : power E false J R) (hi : i ∈ J) :
    coord E false J i x = x ⟨i, hi⟩ := by
  unfold coord coordQ
  rw [Hom.comp_apply, get_apply _ hi]
  exact cell.evalQ_one_false _

theorem ext_false {x y : power E false J R}
    (h : ∀ i ∈ J, coord E false J i x = coord E false J i y) : x = y := by
  funext i
  simpa only [coord_false_apply _ i.property] using h i.val i.property

end power

/-- The marked stage over A. -/
@[implicit_reducible]
def stage (E : Geo) (A : Type) [CommRing A] (t : Bool) (J : Scope) : Space :=
  (Spec A).prod (power E t J)

namespace stage

variable (E : Geo) (A : Type) [CommRing A]

section
variable (t : Bool) (J : Scope)

instance : Over A (stage E A t J) := inferInstanceAs (Over A ((Spec A).prod _))

/-- Base projection. -/
@[implicit_reducible]
def base : Hom (stage E A t J) (Spec A) := Hom.fst _ _

@[implicit_reducible]
def snd : Hom (stage E A t J) (power E t J) := Hom.snd _ _

def origin : Hom (Spec A) (stage E A t J) := Hom.pair (Hom.id _) 0

/-- The coordinate indexed by `i`, evaluated at q if divided and
multiplied by ⌊q⌋ otherwise. Outside J it is zero. -/
def coordQ (i : Axis) (q : ℚ) : Hom (stage E A t J) (Curve (i.color.geo E)) :=
  (power.coordQ E t J i q).comp (snd E A t J)

/-- The level-one coordinate indexed by `i`. -/
def coord (i : Axis) : Hom (stage E A t J) (Curve (i.color.geo E)) :=
  coordQ E A t J i 1

end

def resize (t : Bool) (I J : Scope) : Hom (stage E A t I) (stage E A t J) :=
  (base E A t I).pair ((power.resize E t I J).comp (snd E A t I))

def proj (J : Scope) (d : ℕ+) : Hom (stage E A true J) (stage E A false J) :=
  (base E A true J).pair ((power.proj E J d).comp (snd E A true J))

def step (J : Scope) (d : ℕ+) : Hom (stage E A false J) (stage E A false J) :=
  (base E A false J).pair ((power.step E J d).comp (snd E A false J))

/-- Simultaneous scalar multiplication. -/
def mul (t : Bool) (J : Scope) (n : ℤ) : Hom (stage E A t J) (stage E A t J) :=
  (base E A t J).pair (n • snd E A t J)

variable {A} {B : Type} [CommRing B]

def «change» (φ : A →+* B) (t : Bool) (J : Scope) :
    Hom (stage E B t J) (stage E A t J) :=
  ((Spec.map φ).comp (base E B t J)).pair (snd E B t J)

variable {E} {t : Bool} {J : Scope}

theorem ext {x y : stage E A t J R} (hbase : x.1 = y.1)
    (h : ∀ i ∈ J, ∀ q, coordQ E A t J i q x = coordQ E A t J i q y) : x = y :=
  Prod.ext hbase (power.ext h)

theorem ext_false {x y : stage E A false J R} (hbase : x.1 = y.1)
    (h : ∀ i ∈ J, coord E A false J i x = coord E A false J i y) : x = y :=
  Prod.ext hbase (power.ext_false h)

/-- Global regular functions are determined by origin restriction. -/
class RegAPI : Prop where
  origin_injective {E : Geo} {A : Type} [CommRing A] [Smooth E A]
    {t : Bool} {J : Scope} : Function.Injective (origin E A t J).reg

end stage
end AG
end OAI.NumberTheory.BSD
