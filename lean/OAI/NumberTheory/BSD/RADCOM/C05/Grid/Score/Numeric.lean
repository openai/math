module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Numeric data for the four-curve score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-! ## Masks for coordinate faces -/

/-- Freed axes in a block. -/
abbrev Mask := Bool × Bool

namespace Mask

def pin : Mask := (false, false)
def left : Mask := (true, false)
def right : Mask := (false, true)
def both : Mask := (true, true)

def free (i : Mask) : ℕ := i.1.toNat + i.2.toNat

end Mask

/-- Freed axes in both blocks. -/
abbrev Label := Mask × Mask

namespace Label

def free (i : Label) : ℕ := i.1.free + i.2.free

def P : Label := (.pin, .pin)
def A : Label := (.left, .pin)
def B : Label := (.right, .pin)
def C : Label := (.pin, .left)
def H : Label := (.pin, .right)
def X : Label := (.right, .right)
def Y : Label := (.both, .left)
def Z : Label := (.left, .both)
def D : Label := (.both, .both)

end Label

/-! ## Numerical behavior -/

structure Values where
  k : ℝ
  t : ℝ
  r : Label → ℝ

namespace Values

variable (v : Values)

structure Good : Prop where
  lower_t : v.r .D ≤ v.t
  lower_k : v.r .X + v.r .Y + v.r .Z ≤ v.t + v.k
  upper_t : v.t ≤ min (min (v.r .X) (v.r .Y)) (v.r .Z)
  upper_k : v.k ≤ min (v.r .B + v.r .H)
    (min (min (v.r .A + v.r .B) (v.r .A + v.r .H))
      (min (v.r .C + v.r .B) (v.r .C + v.r .H)))


def ExactT : Prop := v.r .D = v.t

def ExactK : Prop := v.r .X + v.r .Y + v.r .Z = v.t + v.k

structure Step (a b c : Values) : Prop where
  mid_k : 2 * b.k ≤ a.k + c.k
  mid_t : 2 * b.t ≤ a.t + c.t
  down_t : b.ExactT → a.ExactT
  down_k : b.ExactK → a.t + c.t = 2 * b.t → a.ExactK

end Values

/-! ## Pairs of 2×2 blocks -/

/-- Coordinates along cost directions (1,0,0), (0,1,0), (1,1,1). -/
abbrev Block := Fin 3 → ℝ

namespace Block

def ofEntries (a b x : ℝ) : Block := ![a - x, b - x, x]

variable (U : Block)

def a : ℝ := U 0 + U 2
def b : ℝ := U 1 + U 2
def x : ℝ := U 2

def det : ℝ := U.a * U.b - U.x ^ 2

def gap : ℝ := U.a - U.det

structure PSD : Prop where
  a : 0 ≤ U.a
  b : 0 ≤ U.b
  det : 0 ≤ U.det

structure Small (m : ℝ) : Prop extends U.PSD where
  left : U.a + m * |U.x| ≤ 1
  right : U.b + m * |U.x| ≤ 1

def factor (i : Mask) : ℝ :=
  match i with
  | (false, false) => 1
  | (true, false) => U.a
  | (false, true) => U.b
  | (true, true) => U.det

def In (S : Subfield ℝ) : Prop := ∀ i, U i ∈ S

end Block


/-- Three positive cost rays (the coordinate directions for `Block`),
plus one more (1,1,−1) in entry description. -/
inductive Ray
  | axis (i : Fin 3)
  | anti

def Ray.vec : Ray → Block
  | .axis i => Pi.single i 1
  | .anti => Block.ofEntries 1 1 (-1)

abbrev Duo := Bool → Block

namespace Duo

variable (u : Duo)

def cap (i : Label) : ℝ := (u false).factor i.1 * (u true).factor i.2

def model : ℝ := u.cap .X + u.cap .Y + u.cap .Z - u.cap .D

def Small (m : ℝ) : Prop := ∀ b, (u b).Small m

def In (S : Subfield ℝ) : Prop := ∀ b, (u b).In S

def Box (S : Subfield ℝ) : Prop := u.In S ∧ u.Small 1

def cost (b : Bool) (d : Ray) (t : ℝ) : Duo := Pi.single b (t • d.vec)

inductive Cost (S : Subfield ℝ) : Duo → Prop
  | step (b : Bool) (d : Ray) {t : ℝ} : t ∈ S → 0 ≤ t → Cost S (cost b d t)

end Duo


/-- Numerical behavior of a full grid on a small box of widths. -/
structure FullProfile (S : Subfield ℝ) (v : Duo → Values) : Prop where
  good {u : Duo} : u.Box S → (v u).Good
  cap {u : Duo} : u.Box S → (v u).r = u.cap
  step {u d : Duo} : Duo.Cost S d → u.Box S → (u + d).Box S → (u + d + d).Box S →
    Values.Step (v u) (v (u + d)) (v (u + d + d))


end OAI.NumberTheory.BSD.RADCOM.C05.Four
