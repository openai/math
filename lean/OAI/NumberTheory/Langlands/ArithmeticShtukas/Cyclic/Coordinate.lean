module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Group

/-!
# The scheme fiber of a Satake parameter

Paper 5, def:fiber. We work directly with coordinate rings,
using the universal property for the ring of the group (and also recording
integrality and point-separation, all to be proved in the concrete construction).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-- Coordinate ring of the dual group. The same ring represents the
Frobenius coset via the source-indexed convention. -/
structure Coordinate (n : ℕ) (E : Type) where
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra ℂ ring]
  /-- Universal matrices. -/
  x : D n E ring
  eval {R : Type} [CommRing R] [Algebra ℂ R] (y : D n E R) : ring →ₐ[ℂ] R
  eval_x {R : Type} [CommRing R] [Algebra ℂ R] (y : D n E R) :
    mapD (eval y).toRingHom x = y
  unique {R : Type} [CommRing R] [Algebra ℂ R] (f : ring →ₐ[ℂ] R) :
    eval (mapD f.toRingHom x) = f
  [isDomain : IsDomain ring]
  dense {a b : ring} : (∀ g : D n E ℂ, eval g a = eval g b) → a = b

attribute [instance] Coordinate.commRing Coordinate.algebra Coordinate.isDomain

variable {n : ℕ} {E : Type}

instance : CoeSort (Coordinate n E) Type := ⟨Coordinate.ring⟩

namespace Coordinate

variable (O : Coordinate n E) (θ : Equiv.Perm E) (s : D n E ℂ)

/-- `D`-invariants, for the conjugation action on `D θ`. -/
def Invariant (a : O) : Prop :=
  ∀ g y : D n E ℂ, O.eval (twist θ g y) a = O.eval y a

/-- Ideal of the fiber through `s`: specialize invariant functions
to their value at `s`. -/
def ideal : Ideal O :=
  Ideal.span ((fun a => a - algebraMap ℂ O (O.eval s a)) '' {a | O.Invariant θ a})

/-- Ring of functions on the *scheme* fiber, without reduction. -/
abbrev Fiber : Type := O ⧸ O.ideal θ s

/-- Specialization. -/
def specialize : O →ₐ[ℂ] O.Fiber θ s :=
  Ideal.Quotient.mkₐ ℂ _

/-- Universal coset element on the fiber. -/
def point : D n E (O.Fiber θ s) :=
  mapD (O.specialize θ s).toRingHom O.x

end Coordinate

/-- Existence of the coordinate ring. -/
def CoordinateExists : Prop :=
  ∀ (n : ℕ) (E : Type) [Finite E], Nonempty (Coordinate n E)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
