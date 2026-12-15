/-
The binary forms for the (3,4,5) case draw on the following work.

* J. Edwards, “A complete solution to X^2 + Y^3 + Z^5 = 0” (2004).
* S. Siksek and M. Stoll, “Partial descent on hyperelliptic curves and the generalized
  Fermat equation x^3+y^4+z^5=0” (2012), arXiv:1103.1979.
-/
module

public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

local notation:73 n:74 " ⬝ " x:73 => (n : ℕ) • x

/--
A degree-twelve binary form in a slightly modified polar basis.
Slot i corresponds to the monomial

  (choose(12,i) / w(i)) * u^(12-i) * v^i,

where w(i)=1 except that w(6)=7. This convention gives convenient
integrality properties in our application.
-/
structure Form (R : Type) where
  (a0 : R) (a1 : R) (a2 : R) (a3 : R) (a4 : R) (a5 : R) (a6 : R)
  (a7 : R) (a8 : R) (a9 : R) (a10 : R) (a11 : R) (a12 : R)

inductive Slot where
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | i10 | i11 | i12

def Slot.deg : Slot → ℕ
  | .i0 => 0
  | .i1 => 1
  | .i2 => 2
  | .i3 => 3
  | .i4 => 4
  | .i5 => 5
  | .i6 => 6
  | .i7 => 7
  | .i8 => 8
  | .i9 => 9
  | .i10 => 10
  | .i11 => 11
  | .i12 => 12

variable {R S : Type}

namespace Form

def get (v : Form R) : Slot → R
  | .i0 => v.a0
  | .i1 => v.a1
  | .i2 => v.a2
  | .i3 => v.a3
  | .i4 => v.a4
  | .i5 => v.a5
  | .i6 => v.a6
  | .i7 => v.a7
  | .i8 => v.a8
  | .i9 => v.a9
  | .i10 => v.a10
  | .i11 => v.a11
  | .i12 => v.a12

def ofFn (f : Slot → R) : Form R :=
  ⟨f .i0, f .i1, f .i2, f .i3, f .i4, f .i5, f .i6, f .i7, f .i8, f .i9, f .i10, f .i11, f .i12⟩

lemma get_ofFn (f : Slot → R) (i : Slot) : (ofFn f).get i = f i := by
  cases i <;> rfl

lemma ext {v w : Form R} (h : ∀ i, v.get i = w.get i) : v = w :=
  congrArg ofFn (funext h)

def map (f : R → S) (v : Form R) : Form S :=
  ⟨f v.a0, f v.a1, f v.a2, f v.a3, f v.a4, f v.a5, f v.a6, f v.a7, f v.a8, f v.a9, f v.a10,
   f v.a11, f v.a12⟩

lemma get_map (f : R → S) (v : Form R) (i : Slot) :
    (v.map f).get i = f (v.get i) := by
  cases i <;> rfl

/-- Swap the two slots of the ambient frame. -/
def swap (v : Form R) : Form R :=
  ⟨v.a12, v.a11, v.a10, v.a9, v.a8, v.a7, v.a6, v.a5, v.a4, v.a3, v.a2, v.a1, v.a0⟩

lemma map_swap (f : R → S) (v : Form R) :
    v.swap.map f = (v.map f).swap := rfl

/-- Scaling the second vector of the frame. -/
def scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) : Form R :=
  ⟨a^0 * v.a0, a^1 * v.a1, a^2 * v.a2, a^3 * v.a3, a^4 * v.a4, a^5 * v.a5, a^6 * v.a6, a^7 * v.a7,
   a^8 * v.a8, a^9 * v.a9, a^10 * v.a10, a^11 * v.a11, a^12 * v.a12⟩

lemma get_scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) (i : Slot) :
    (v.scale a).get i = a^i.deg * v.get i := by
  cases i <;> rfl

/-- Add a times the first vector of the frame to the second:
slot i is the sum over j ≤ i with coefficient

  (choose(i,j) * w(i) / w(j)) * a^(i-j).
-/
def shear [Add R] [Mul R] [SMul ℕ R] (v : Form R) (a : R) : Form R :=
  ⟨v.a0,
   v.a1 + a * v.a0,
   v.a2 + a * (2 ⬝ v.a1 + a * v.a0),
   v.a3 + a * (3 ⬝ v.a2 + a * (3 ⬝ v.a1 + a * v.a0)),
   v.a4 + a * (4 ⬝ v.a3 + a * (6 ⬝ v.a2 + a * (4 ⬝ v.a1 + a * v.a0))),
   v.a5 + a * (5 ⬝ v.a4 + a * (10 ⬝ v.a3 + a * (10 ⬝ v.a2 + a * (5 ⬝ v.a1 + a * v.a0)))),
   v.a6 + a * (42 ⬝ v.a5 + a * (105 ⬝ v.a4 + a * (140 ⬝ v.a3 + a * (105 ⬝ v.a2 + a * (42 ⬝ v.a1 +
     a * (7 ⬝ v.a0)))))),
   v.a7 + a * (v.a6 + a * (21 ⬝ v.a5 + a * (35 ⬝ v.a4 + a * (35 ⬝ v.a3 + a * (21 ⬝ v.a2 + a * (7 ⬝
     v.a1 + a * v.a0)))))),
   v.a8 + a * (8 ⬝ v.a7 + a * (4 ⬝ v.a6 + a * (56 ⬝ v.a5 + a * (70 ⬝ v.a4 + a * (56 ⬝ v.a3 + a *
     (28 ⬝ v.a2 + a * (8 ⬝ v.a1 + a * v.a0))))))),
   v.a9 + a * (9 ⬝ v.a8 + a * (36 ⬝ v.a7 + a * (12 ⬝ v.a6 + a * (126 ⬝ v.a5 + a * (126 ⬝ v.a4 + a
     * (84 ⬝ v.a3 + a * (36 ⬝ v.a2 + a * (9 ⬝ v.a1 + a * v.a0)))))))),
   v.a10 + a * (10 ⬝ v.a9 + a * (45 ⬝ v.a8 + a * (120 ⬝ v.a7 + a * (30 ⬝ v.a6 + a * (252 ⬝ v.a5 +
     a * (210 ⬝ v.a4 + a * (120 ⬝ v.a3 + a * (45 ⬝ v.a2 + a * (10 ⬝ v.a1 + a * v.a0))))))))),
   v.a11 + a * (11 ⬝ v.a10 + a * (55 ⬝ v.a9 + a * (165 ⬝ v.a8 + a * (330 ⬝ v.a7 + a * (66 ⬝ v.a6 +
     a * (462 ⬝ v.a5 + a * (330 ⬝ v.a4 + a * (165 ⬝ v.a3 + a * (55 ⬝ v.a2 + a * (11 ⬝ v.a1 + a *
     v.a0)))))))))),
   v.a12 + a * (12 ⬝ v.a11 + a * (66 ⬝ v.a10 + a * (220 ⬝ v.a9 + a * (495 ⬝ v.a8 + a * (792 ⬝ v.a7
     + a * (132 ⬝ v.a6 + a * (792 ⬝ v.a5 + a * (495 ⬝ v.a4 + a * (220 ⬝ v.a3 + a * (66 ⬝ v.a2 + a
     * (12 ⬝ v.a1 + a * v.a0)))))))))))⟩

def hor10 [Add R] [Mul R] [Pow R ℕ] [SMul ℕ R] (m : R) (n : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : R) : R :=
  m^10 * c0 + n ⬝ (m^9 * c1 + n ⬝ (m^8 * c2 + n ⬝ (m^7 * c3 + n ⬝ (m^6 * c4 + n ⬝ (m^5 * c5 + n ⬝
    (m^4 * c6 + n ⬝ (m^3 * c7 + n ⬝ (m^2 * c8 + n ⬝ (m^1 * c9 + n ⬝ c10)))))))))

/--
Evaluate the binary form and its Hessian (in normalized polar conventions).
Compute by contracting the symmetric 12-tensor with 10 copies of (m,n):
the Hessian is the determinant of the resulting 2-by-2 matrix.
-/
def eval [Add R] [Sub R] [Mul R] [Pow R ℕ] [SMul ℕ R]
    (v : Form R) (m : R) (n : ℕ) : R × R :=
  let a := hor10 m n v.a0 (10 ⬝ v.a1) (45 ⬝ v.a2) (120 ⬝ v.a3) (210 ⬝ v.a4) (252 ⬝ v.a5) (30 ⬝
    v.a6) (120 ⬝ v.a7) (45 ⬝ v.a8) (10 ⬝ v.a9) v.a10
  let b := hor10 m n v.a1 (10 ⬝ v.a2) (45 ⬝ v.a3) (120 ⬝ v.a4) (210 ⬝ v.a5) (36 ⬝ v.a6) (210 ⬝
    v.a7) (120 ⬝ v.a8) (45 ⬝ v.a9) (10 ⬝ v.a10) v.a11
  let c := hor10 m n v.a2 (10 ⬝ v.a3) (45 ⬝ v.a4) (120 ⬝ v.a5) (30 ⬝ v.a6) (252 ⬝ v.a7) (210 ⬝
    v.a8) (120 ⬝ v.a9) (45 ⬝ v.a10) (10 ⬝ v.a11) v.a12
  (m^2 * a + n ⬝ (2 ⬝ (m * b)) + n ⬝ (n ⬝ c), a * c - b^2)

end Form

variable [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [SMul ℕ R]

/- Universal charts: the form in the frame (P, rotated normalized gradient at P)
where we take the gradient of either the form Z or its normalized Hessian Y.
These are formulas in the invariants (x,y,z) at P. -/

def chartZ (x y z : R) : Form R :=
  ⟨z,
   0,
   y * z,
   2 ⬝ (x * z),
   -(3 ⬝ (y^2 * z)),
   -(4 ⬝ (x * y * z)),
   35 ⬝ (y^3 * z) + 80 ⬝ z^6,
   6 ⬝ (x * y^2 * z),
   -(7 ⬝ (y^4 * z)) + 128 ⬝ (y * z^6),
   -(8 ⬝ (x * y^3 * z)) + 640 ⬝ (x * z^6),
   9 ⬝ (y^5 * z) - 2016 ⬝ (y^2 * z^6),
   10 ⬝ (x * y^4 * z) - 5120 ⬝ (x * y * z^6),
   -(11 ⬝ (y^6 * z)) + 11264 ⬝ (y^3 * z^6) + 102400 ⬝ z^11⟩

def chartY (x y z : R) : Form R :=
  ⟨z,
   -x,
   -(z^4),
   x * z^3,
   4 ⬝ (y^3 * z^2) + z^7,
   -(12 ⬝ (x * y^3 * z)) - x * z^6,
   -(144 ⬝ y^6) - 196 ⬝ (y^3 * z^5) - 7 ⬝ z^10,
   52 ⬝ (x * y^3 * z^4) + x * z^9,
   -(48 ⬝ (y^6 * z^3)) + 88 ⬝ (y^3 * z^8) + z^13,
   432 ⬝ (x * y^6 * z^2) - 136 ⬝ (x * y^3 * z^7) - x * z^12,
   3456 ⬝ (y^9 * z) + 1232 ⬝ (y^6 * z^6) - 200 ⬝ (y^3 * z^11) - z^16,
   -(20736 ⬝ (x * y^9)) - 3312 ⬝ (x * y^6 * z^5) + 280 ⬝ (x * y^3 * z^10) + x * z^15,
   -(98496 ⬝ (y^9 * z^4)) - 6992 ⬝ (y^6 * z^9) + 380 ⬝ (y^3 * z^14) + z^19⟩

variable [Zero S] [Add S] [Sub S] [Neg S] [Mul S] [Pow S ℕ] [SMul ℕ S]

/-- Preservation of polynomial operations. -/
structure Preserves (f : R → S) : Prop where
  zero : f 0 = 0
  add (x y : R) : f (x+y) = f x + f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  mul (x y : R) : f (x*y) = f x * f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  smul (k : ℕ) (x : R) : f (k ⬝ x) = k ⬝ f x

namespace Preserves

variable {f : R → S} (h : Preserves f)
include h

lemma scale (v : Form R) (a : R) :
    (v.scale a).map f = (v.map f).scale (f a) := by
  refine Form.ext fun i => ?_
  rw [Form.get_map, Form.get_scale, h.mul, h.pow, Form.get_scale, Form.get_map]

lemma shear (v : Form R) (a : R) :
    (v.shear a).map f = (v.map f).shear (f a) := by
  simp only [Form.map, Form.shear, h.add, h.mul, h.smul]

lemma eval (v : Form R) (m : R) (n : ℕ) :
    (f (v.eval m n).1, f (v.eval m n).2) = (v.map f).eval (f m) n := by
  simp only [Form.map, Form.eval, Form.hor10, h.add, h.mul, h.sub, h.pow, h.smul]

lemma map_chartZ (x y z : R) :
    (chartZ x y z).map f = chartZ (f x) (f y) (f z) := by
  simp only [Form.map, chartZ, h.zero, h.add, h.neg, h.sub, h.mul, h.pow, h.smul]

lemma map_chartY (x y z : R) :
    (chartY x y z).map f = chartY (f x) (f y) (f z) := by
  simp only [Form.map, chartY, h.add, h.neg, h.sub, h.mul, h.pow, h.smul]

end Preserves

lemma intCast_preserves (A : Type) [CommRing A] : Preserves (Int.cast : ℤ → A) := by
  constructor <;> simp [nsmul_eq_mul]

end OAI.NumberTheory.Beal.Edwards
