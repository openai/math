module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.GaussSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open Abelian
open Polynomial

open scoped Classical in
def phase (n : ℕ) (z : ℂ) : Multiplicative (ZMod n) →* ℂ :=
  if h : n ≠ 0 ∧ z^n = 1 then
    { toFun := fun x => z ^ x.toAdd.val
      map_one' := by simp
      map_mul' := by
        have : NeZero n := ⟨h.1⟩
        intro x y
        rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h.2]
    }
  else 1

variable {q : Nat.Primes} {n : ℕ} (χ : Character q n)

def dir (z : ℂ) : DirichletCharacter ℂ q.val :=
  MulChar.ofUnitHom ((phase n z).comp χ.hom).toHomUnits

def geo (z : ℂ) : Galois ℚ →* ℂ :=
  (invMonoidHom (α := ℂ)).comp ((phase n z).comp χ.abs)

theorem dir_pow (hn : n ≠ 0) {z : ℂ} (hz : z^n = 1) (u : (ZMod q.val)ˣ) :
    χ.dir z u = z ^ (χ u).val := by
  rw [dir, MulChar.ofUnitHom_coe, phase, _root_.dite_eq_left ⟨hn,hz⟩]
  rfl

theorem geo_apply (z : ℂ) (g : Galois ℚ) :
    χ.geo z g = (χ.dir z (cyclo ℚ q.val g))⁻¹ := by
  rw [dir, MulChar.ofUnitHom_coe]
  rfl

variable (A : Points ℚ)

def L (z : ℂ) : ℂ := A.twistValue (χ.geo z)

def Sound : Prop := ∀ z : ℂ, z^n = 1 → A.TwistOk (χ.geo z)

def theta (z : ℂ) : ℂ :=
  gaussSum (χ.dir z)⁻¹ ZMod.stdAddChar * χ.L A z / A.period

def V : ℂ :=
  ∏ z ∈ primitiveRoots n ℂ,
    (Real.sqrt q.val : ℂ)^A.dim * χ.L A z / A.period

def IsTheta (Θ : Polynomial ℤ) : Prop :=
  Θ.eval 1 = 0 ∧ ∀ z : ℂ, z^n = 1 → z ≠ 1 → aeval z Θ = χ.theta A z

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
