module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class

/-!
# Regulator columns of an extension

Definitions for reading regulators at real and finite places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open ExtQ
open scoped TensorProduct ComplexConjugate

variable (V : Cord meshQ)

/-- We are in the honest setting with no $F^0$. -/
structure Negative : Prop extends V.Honest where
  van : V.hodge.F 0 = ⊥

/-- Space of simultaneous columns, prior to taking classes. -/
@[ext] structure Letter where
  arch : ℂ ⊗[ℚ] V.space
  z (ℓ : Nat.Primes) : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space

/-- Continuous cocycle for the twisted (i.e., actual) $ℓ$-adic representation.
Continuity detected by all matrix coefficients. -/
structure Cocycle (ℓ : Nat.Primes) (z : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space) : Prop where
  mul (g h) : z (g*h) = z g + V.gal ℓ g (z h)
  cont (e : Module.Dual ℚ_[ℓ.val] (ℚ_[ℓ.val] ⊗[ℚ] V.space)) : Continuous fun g => e (z g)

/-- A chip reads the regulators of an extension of the unit by $V$.
Its columns use a choice of rational, real-invariant lift of 1. -/
structure Chip where
  U : Cord meshQ
  i : V.space →ₗ[ℚ] U.space
  p : U.space →ₗ[ℚ] ℚ
  seq : V.SeqQ U (unit meshQ) i p
  neg : V.Negative
  honest : U.Honest
  lift : U.space
  p_lift : p lift = 1
  real_lift : U.real lift = lift
  col : V.Letter
  /-- Difference between lifts, before passing to real Deligne class. -/
  arch : emb ℂ lift - i.baseChange ℂ col.arch ∈ U.hodge.F 0
  /-- Boundary cocycle, before passing to class. -/
  gal (ℓ : Nat.Primes) (g) :
    U.gal ℓ g (emb _ lift) - emb _ lift = i.baseChange _ (col.z ℓ g)

def Letter.equiv :
    V.Letter ≃ ((ℂ ⊗[ℚ] V.space) × (∀ ℓ : Nat.Primes, GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space)) where
  toFun x := (x.arch, x.z)
  invFun x := ⟨x.1, x.2⟩

instance : AddCommGroup V.Letter := (Letter.equiv V).addCommGroup
instance : Module ℚ V.Letter := (Letter.equiv V).addEquiv.module ℚ

/-- Effect of changing the lift. -/
def Letter.loop (x : V.space) : V.Letter where
  arch := emb ℂ x
  z ℓ g := V.gal ℓ g (emb _ x) - emb _ x

variable {V}

/-- Columns give well-defined real Deligne and Galois classes. -/
structure Letter.Good (c : V.Letter) : Prop where
  real : V.real.baseChange ℂ c.arch = changeV conj c.arch
  cocycle (ℓ : Nat.Primes) : V.Cocycle ℓ (c.z ℓ)

abbrev Chip.cls (C : V.Chip) : (unit meshQ).Ext V := C.seq.cls

namespace Letter

variable (a b : V.Letter)

@[simp] theorem arch_zero : (0 : V.Letter).arch = 0 := rfl
@[simp] theorem z_zero : (0 : V.Letter).z = 0 := rfl
@[simp] theorem arch_add : (a + b).arch = a.arch + b.arch := rfl
@[simp] theorem z_add : (a + b).z = a.z + b.z := rfl
@[simp] theorem arch_sub : (a - b).arch = a.arch - b.arch := rfl
@[simp] theorem z_sub : (a - b).z = a.z - b.z := rfl
@[simp] theorem arch_smul (q : ℚ) : (q • a).arch = q • a.arch := rfl
@[simp] theorem z_smul (q : ℚ) : (q • a).z = q • a.z := rfl
@[simp] theorem arch_loop (x : V.space) : (loop V x).arch = emb ℂ x := rfl

theorem z_loop (x : V.space) (ℓ g) :
    (loop V x).z ℓ g = V.gal ℓ g (emb _ x) - emb _ x := rfl

end Letter

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
