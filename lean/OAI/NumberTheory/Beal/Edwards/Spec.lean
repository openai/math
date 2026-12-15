module

public import OAI.NumberTheory.Beal.Edwards.Form

/-!
# Specification of the descent and finite verification

See Form for context/credits.

The equation is written z⁵ + y³ + u⁴ = 0 with integer z,y.
We arrange a height bound of 2^270 via cyclic inequalities.

* `Bad` is the primitive solution predicate after this preliminary step.
* The descent with binary forms reduces `Bad` to `Obstruction`, a predicate that uses
  only small search ranges and integer arithmetic.
* The finite search verification will show that `Obstruction` is impossible.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

def height (zy : ℤ × ℤ) : ℕ := max (zy.1.natAbs ^ 5) (zy.2.natAbs ^ 3)

structure Bad (z y : ℤ) : Prop where
  nonzeroZ : z ≠ 0
  nonzeroY : y ≠ 0
  primitive : z.gcd y = 1
  height_le : height (z, y) ≤ 2^270
  equation : ∃ u : ℕ, 0 < u ∧ z^5 + y^3 + (u:ℤ)^4 = 0

/-- Properties needed in the last step of the search: reducedness and a
representation of a target solution. -/
structure Last (v : Form ℤ) : Prop where
  small1 : height (v.eval 1 0) ≤ 16 * height (v.eval 0 1)
  small2 : height (v.eval 0 1) ≤ 16 * height (v.eval 1 1)
  small3 : height (v.eval 0 1) ≤ 16 * height (v.eval (-1) 1)
  represents : ∃ m : ℤ, ∃ n : ℕ, m.natAbs ≤ 25 ∧ n ≤ 15 ∧ m.gcd n = 1 ∧
    Bad (v.eval m n).1 (v.eval m n).2

/-- Here x,y,z are the *new* (reduced) invariants, not those in the target solution. -/
structure Obstruction (v : Form ℤ) (x y z : ℤ) : Prop where
  nonzero : z ≠ 0 ∨ y ≠ 0
  syzygy : z^5 + y^3 + x^2 = 0
  nonneg : 0 ≤ x
  boundZ : z.natAbs ≤ 768
  boundY : y.natAbs ≤ 90000
  boundB : 2 * v.a1.natAbs ≤ 600 + z.natAbs
  boundC : v.a2.natAbs ≤ v.a1.natAbs + 2 * z.natAbs
  hessian : y = z * v.a2 - v.a1^2
  jacobian : 2*x = z * (z * v.a3 - v.a1 * v.a2) - 2 * v.a1 * y
  transvectant : z * v.a4 - 4 * v.a1 * v.a3 + 3 * v.a2^2 = 0
  recoverZ : v.scale z = (chartZ x y z).shear v.a1
  recoverY : v.scale (2*y) =
    ((chartY x y z).scale 2).shear (z * v.a3 - v.a1 * v.a2)
  last : Last v

end OAI.NumberTheory.Beal.Edwards
