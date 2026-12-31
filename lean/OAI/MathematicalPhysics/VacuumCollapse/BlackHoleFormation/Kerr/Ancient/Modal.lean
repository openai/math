module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.System
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Base

/-!
# Modal system

Single spherical harmonic order after removing spin dependence by
scalar projection; before or after splitting parity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false

@[expose] public section
noncomputable section

open Dir Bi Slot

variable [Strip]

def scalarOps {K : Type} [RCLike K] (ℓ : ℕ) : Ops (Base → K) where
  diff
    | d, _ => D
    | n, _ => N
    | p, s => raiseCoeff ℓ s • LinearMap.id
    | q, s => raiseCoeff ℓ (-s) • LinearMap.id
  x := x • LinearMap.id

namespace Modal

section Ground
variable {K : Type} [RCLike K] (ℓ : ℕ)

structure Solution (a : A (Base → K)) : Prop where
  mode : A.Moded ℓ a
  reg : ∀ i k, Regular 3 (a i k)
  eqn : IsWeyl ((scalarOps ℓ).curl a)

structure Estimates (a : A (Base → K)) : Prop where
  pb : ∀ k, Bdd (a p k)
  qb : ∀ k, Bdd (a q k)
  far : ∃ δ ∈ Set.Ioo (0:ℝ) 1, Far δ ((scalarOps ℓ).curl a dp dp)

structure Primitive (a : A (Base → K)) (z : Z (Base → K)) : Prop where
  mode : Z.Moded ℓ z
  reg : ∀ k, Regular 2 (z k)
  eqn : (scalarOps ℓ).gauge z = a

end Ground

def mass (a : A Scalar) := r * (a p dq + x * a p q + F * a p nq)
def spin (a : A Scalar) := r ^ 2 * (a p dn - a p d + F * a p n)

abbrev CScalar := Base → ℂ

end Modal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
