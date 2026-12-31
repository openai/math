module

public import OAI.NumberTheory.Langlands.FjordSticker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge

/-!
# EP sale data

For a left sparse arrow x ⟶ y, the sale specifies right arrows
x ⟶ x' ← z ⟶ y' ← y, and a companion left arrow x' ⟶ y'.
Widths and clearance matter (see `Good`). Backwards arrows will be used
where invertible; this is not a condition in the syntax here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT DG

variable {I J : Type} {M : Machine I} {N : Machine J}
variable {H : Hedge M}

/-- The auxiliary vertices, like the two endpoints, should be sparse vertices
on the left. -/
structure Invoice (π : J → I) (K : Hedge N)
    {x y : Sparse H} (_f : (sparse H).graph.edge x y) where
  x' : Sparse H
  z : Sparse H
  y' : Sparse H
  f' : (sparse H).graph.edge x' y'
  i : Edge K (x.val.reweave π) (x'.val.reweave π)
  a : Edge K (z.val.reweave π) (x'.val.reweave π)
  b : Edge K (z.val.reweave π) (y'.val.reweave π)
  j : Edge K (y.val.reweave π) (y'.val.reweave π)

variable {π : J → I} {K : Hedge N} {x y : Sparse H} {f : (sparse H).graph.edge x y}

structure Invoice.Good (c : Invoice π K f) (B : Bridge M N) : Prop where
  width_x : x.val.width = c.x'.val.width
  width_z : x.val.width = c.z.val.width
  width_y : y.val.width = c.y'.val.width
  square : B.Cleared f.shoot.mx c.j.shoot.mx c.i.shoot.mx c.f'.shoot.mx
  triangle : B.Cleared (Shoot.id M (c.z.val.root M)).mx
    c.b.shoot.mx c.a.shoot.mx c.f'.shoot.mx

/-- Every left vertex gives a right vertex. -/
def Honors (π : J → I) (H : Hedge M) (K : Hedge N) :=
  ∀ x : Sparse H, Grown K (x.val.reweave π)

abbrev Honors.vertex (r : Honors π H K) (x : Sparse H) : K.grove.V :=
  ⟨_,r x⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
