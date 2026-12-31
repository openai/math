module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Window model

A common interface for reading specializations at a window,
e.g. in a BT space at an evaluation or at the aggregate place.
Here `L` is a bounded lattice and only strict monotonicity of
lengths is demanded there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {u : R.Place} {L : Type} [Lattice L] [BoundedOrder L]

/-- Specialization to [a,b] in a window lattice; `len` is in absolute units.

The length function on reductions is typically `u.len` (aggregate at a place),
or `e.len` for an evaluation. -/
def WindowModel (s : Specialization u) (length : R.C → ℝ)
    (X : R.Bundle) (a b : ℝ) (len : L → ℝ)
    (sp : X.Cut → L) : Prop :=
  StrictMono len ∧ ∃ f : BoundedLatticeHom (Sb (u.reduce a b X.obj)) L,
    (∀ x, len (f x) = length x.obj) ∧ ∀ z, sp z = f (s.sp a b X z)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
