module

public import OAI.NumberTheory.Langlands.PrimeFact

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

/-!
# Moving window point and spindle flow data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

/-- Variable point in the window of height t. -/
structure Stream (p : Nat.Primes) {R : Arith} (v : R.Place) (X : R.Bundle) where
  win : AinfC p → (t : ℝ) → Sb (v.reduce 0 t X.obj)

namespace Stream

variable {p : Nat.Primes} {R : Arith} {v : R.Place} {X : R.Bundle}

instance : Inhabited (Stream p v X) := ⟨⟨fun _ _ => ⊥⟩⟩

variable (s : Stream p v X)

/-- Lattice interpretation. For t < 0, the scalar t. -/
def Y (y : AinfC p) (t : ℝ) : v.Lat X := v.grow 0 t X (s.win y t)

private theorem sc_zero : v.scalarLat X 0 = 0 :=
  Place.Lat.form_injective (Form.shift_zero ..)

theorem nonneg (y) {t} (ht : 0 ≤ t) : 0 ≤ s.Y y t := by
  simpa only [Y, min_eq_left ht, sc_zero] using v.grow_lower 0 t X (s.win y t)

theorem upper (y) (t) : s.Y y t ≤ v.scalarLat X t :=
  v.grow_upper 0 t X (s.win y t)

@[simp] theorem at_zero (y) : s.Y y 0 = 0 :=
  le_antisymm (by simpa only [sc_zero] using s.upper y 0) (s.nonneg y le_rfl)

/-- Project through a register map on the same windows. -/
def push (Z : R.Bundle) (f : Mor X.obj Z.obj) : Stream p v Z where
  win y t := ((v.reduce 0 t).map f).push (s.win y t)

end Stream

/-- Motion system data on a spindle in a given arithmetic base.
Only expected to obey the motion laws for fitting requests, at
matching evaluations, and in a joint Jensen-primitive regime
(including any other desired primitive data). -/
structure Flow (B : Base) (s : Spindle B.R) where
  stream (w : ℝ) (p : Nat.Primes) {F : GField} :
    (F →+* Cp p) → Request F → Stream p (B.prime p) (s.X w)

namespace Flow

variable {B : Base} {s : Spindle B.R} (d : Flow B s)

abbrev Y (w : ℝ) (p : Nat.Primes) {F : GField} (ι : F →+* Cp p) (r : Request F) :=
  (d.stream w p ι r).Y

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
