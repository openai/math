module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# A tensor criterion for PP synthetic categories

Suppose we have a small quiver with tensor words strictly associative
on vertices and whiskerings on both sides. These satisfy coherence
in a realization `e`, and a further `Grid` compatibility condition
about prices on spectators from the universal abelian category.
Then there is a choice of this universal category with strict
symmetric tensor extending that structure on the nose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

variable {Q : Shape} [Monoid Q.Lane]

/-- Tensor words and whiskering data. -/
structure Braid (Q : Shape) [Monoid Q.Lane] where
  left (x) {y y'} : Q.Edge y y' → Q.Edge (x * y) (x * y')
  right {x x'} (f : Q.Edge x x') (y : Q.Lane) : Q.Edge (x*y) (x'*y)
  swap (x y) : Q.Edge (x*y) (y*x)

variable {R B : Sheet}

namespace Braid
variable (M : Braid Q)

/-- Coherence conditions, asked only on evaluation. -/
structure Coherent (e : Rep Q R) : Prop where
  left_one {x y} (f : Q.Edge x y) : e.arr (M.left 1 f) = e.arr f
  right_one {x y} (f : Q.Edge x y) : e.arr (M.right f 1) = e.arr f
  left_left (x y) {z z'} (f : Q.Edge z z') :
    e.arr (M.left (x*y) f) = e.arr (M.left x (M.left y f))
  left_right (x) {y y'} (f : Q.Edge y y') (z) :
    e.arr (M.right (M.left x f) z) = e.arr (M.left x (M.right f z))
  right_right {x x'} (f : Q.Edge x x') (y z) :
    e.arr (M.right (M.right f y) z) = e.arr (M.right f (y*z))
  interchange {x x' y y'} (f : Q.Edge x x') (g : Q.Edge y y') :
    e.arr (M.left x' g) ⊚ e.arr (M.right f y) =
      e.arr (M.right f y') ⊚ e.arr (M.left x g)
  swap_swap (x y) :
    e.arr (M.swap y x) ⊚ e.arr (M.swap x y) = (e.ob (x*y)).id
  swap_nat {x x'} (f : Q.Edge x x') (y) :
    e.arr (M.swap x' y) ⊚ e.arr (M.right f y) =
      e.arr (M.left y f) ⊚ e.arr (M.swap x y)
  swap_mul (x y z) :
    e.arr (M.swap (x*y) z) =
      e.arr (M.right (M.swap x z) y) ⊚ e.arr (M.left x (M.swap y z))

/-- A tensor on the target realizes the structure. -/
structure Strict [B.Tensor] (b : Rep Q B) : Prop where
  one : b.ob 1 = 1
  mul (x y) : b.ob (x*y) = b.ob x * b.ob y
  left (x) {y y'} (f : Q.Edge y y') : b.arr (M.left x f) = (b.ob x).id * b.arr f
  right {x x'} (f : Q.Edge x x') (y) : b.arr (M.right f y) = b.arr f * (b.ob y).id
  swap (x y) : b.arr (M.swap x y) = (b.ob x).swap (b.ob y)

/-- `G y` is an exact functor of the left variable; arrows in
the right variable are natural. On generators this two-variable
evaluation is given by tensor words. Moreover all wire prices scale
as expected for arbitrary left spectators.

This condition will suffice to give transverse cylinders, even
though we make no assumption about PP cuts in this interface.
-/
def Grid [R.Length] [B.Length] (e : Rep Q R) (b : Rep Q B) : Prop :=
  ∃ (G : Q.Lane → B.Map R) (_ : ∀ y, (G y).Total) (_ : ∀ y, (G y).PP)
    (η : ∀ {y y'} (_ : Q.Edge y y'), (G y).Trans (G y')),
    (∀ x y, (G y).ob (b.ob x) = e.ob (x*y)) ∧
    (∀ {x x'} (f : Q.Edge x x') (y), (G y).arr (b.arr f) = e.arr (M.right f y)) ∧
    (∀ x {y y'} (g : Q.Edge y y'), (η g).app (b.ob x) = e.arr (M.left x g)) ∧
    ∀ S : B.Ob, ∀ t,
      (show Rep Q R from {
        ob y := (G y).ob S
        arr g := (η g).app S
      }).cost t = S.rk * e.cost t

end Braid

class TensorTheory : Prop where
  free {Q : Shape} {R : Sheet} [R.Ab] [R.Length] [R.Ranked] {e : Rep Q R}
      (valid : e.Valid) (zero : ∃ x, (e.ob x).rk = 0) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked) (b : Rep Q B),
      Free e b
  tensor {Q : Shape} [Monoid Q.Lane] {R : Sheet} [R.Ab] [R.Length] [R.Ranked]
      (M : Braid Q) {e : Rep Q R}
      (valid : e.Valid) (zero : ∃ x, (e.ob x).rk = 0)
      (unit : (e.ob 1).rk = 1) (coherent : M.Coherent e)
      (grid : ∀ {B : Sheet} [B.Ab] [B.Length] [B.Ranked] {b : Rep Q B},
        Free e b → M.Grid e b) :
    ∃ (B : Sheet) (_ : B.Ab) (_ : B.Length) (_ : B.Ranked)
      (_ : B.Tensor) (_ : B.Rectangle) (_ : B.Biexact) (_ : B.ProductLength)
      (b : Rep Q B),
      Free e b ∧ M.Strict b

end OAI.NumberTheory.BSD.RADCOM.C06.PP
