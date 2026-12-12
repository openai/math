module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Algebra
public import Mathlib.Algebra.Algebra.Defs

/-!
# Maps
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter
universe u v

section

variable {K : Type u} {L : Type v}

/-- Apply the internal symbol for a map. -/
@[implicit_reducible]
def liftMap [World] (f : K → L) [Core.Fits.{u}] [Core.Fits.{v}] [Nonempty L]
    (x : ★ K) : ★ L :=
  ☆(f x)

variable [Semiring K] [Semiring L]

class HasRingHom (M : World) (f : K →+* L) [Core.Fits.{u}] [Core.Fits.{v}] : Prop where
  one : liftMap f 1 = 1
  zero : liftMap f 0 = 0
  add : ∀ x y, liftMap f (x + y) = liftMap f x + liftMap f y
  mul : ∀ x y, liftMap f (x * y) = liftMap f x * liftMap f y

theorem HasRingHom.event (f : K →+* L) [Core.Fits.{u}] [Core.Fits.{v}] :
    ∀ᶠ M in World.good, HasRingHom M f := by
  eventually M =>
  constructor
  · transfer; exact map_one _
  · transfer; exact map_zero _
  · transfer; exact map_add _
  · transfer; exact map_mul _

@[implicit_reducible]
def liftRingHom [M : World] (f : K →+* L) [Core.Fits.{u}] [Core.Fits.{v}]
    [HasSemiring M K] [HasSemiring M L] [h : HasRingHom M f] :
    ★ K →+* ★ L where
  toFun := liftMap f
  map_one' := h.one
  map_zero' := h.zero
  map_add' := h.add
  map_mul' := h.mul

end

class HasAlgebra (M : World) (K : Type u) (L : Type v)
    [Core.Fits.{u}] [Core.Fits.{v}] [CommSemiring K] [Semiring L] [Algebra K L] :
    Prop where
  hom : HasRingHom M (algebraMap K L)
  commutes : ∀ x y,
    liftMap (algebraMap K L) x * y = y * liftMap (algebraMap K L) x
  smul : ∀ x y, x • y = liftMap (algebraMap K L) x * y

variable (K : Type u) (L : Type v)
variable [Core.Fits.{u}] [Core.Fits.{v}] [CommSemiring K] [Semiring L] [Algebra K L]

theorem HasAlgebra.event :
    ∀ᶠ M in World.good, HasAlgebra M K L := by
  eventually M =>
  constructor
  · exact ‡(HasRingHom.event (algebraMap K L))
  · transfer; exact Algebra.commutes'
  · transfer; exact Algebra.smul_def'

/-- Lift the algebra structure. Use this in your instance definitions for
specific (distinct) types. Not installed generically, in particular to
avoid a diamond with the identity algebra. -/
@[implicit_reducible]
def starAlgebra [M : World] [HasCommSemiring M K] [HasSemiring M L]
    [h : HasAlgebra M K L] :
    Algebra (★ K) (★ L) where
  toSMul := inferInstance
  algebraMap :=
    letI := h.hom
    liftRingHom (algebraMap K L)
  commutes' := h.commutes
  smul_def' := h.smul

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
