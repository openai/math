module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The square-zero formal-lift ring

It has an exact copy of the field (for canonical lifts), and one formal lift of
every element, assumed only equal to its canonical lift modulo the square-zero ideal.
The interpolation operators on thickness ≤ 2 will supply a representation of this
commutative ring by rational arithmetic operators.

This small coefficient ring is kept separate from the possibly large
noncommutative matrix rings, so that in particular one can discuss points of
schemes with values in it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

local notation "Ω" => AlgebraicClosure ℚ

def Formal := TrivSqZeroExt Ω (Ω →₀ Ω)

namespace Formal
attribute [local instance_reducible] Formal

instance : CommRing Formal := inferInstanceAs (CommRing (TrivSqZeroExt Ω (Ω →₀ Ω)))
instance : Algebra ℚ Formal := inferInstanceAs (Algebra ℚ (TrivSqZeroExt Ω (Ω →₀ Ω)))

/-- Canonical lift. -/
def canon : Ω →ₐ[ℚ] Formal := TrivSqZeroExt.inlAlgHom ℚ Ω (Ω →₀ Ω)

/-- Formal lift. -/
def lift (x : Ω) : Formal := canon x + (TrivSqZeroExt.inr (Finsupp.single x (1 : Ω)) :
    TrivSqZeroExt Ω (Ω →₀ Ω))

/-- Reduction modulo the square-zero ideal. -/
def res : Formal →ₐ[ℚ] Ω := TrivSqZeroExt.fstHom ℚ Ω (Ω →₀ Ω)

@[simp] theorem res_canon (x) : res (canon x) = x := rfl

@[simp] theorem res_lift (x) : res (lift x) = x := by
  rw [lift, map_add, res_canon]
  exact add_zero _

theorem square_zero {a b} (ha : res a = 0) (hb : res b = 0) : a * b = 0 := by
  change TrivSqZeroExt.fst a = 0 at ha
  change TrivSqZeroExt.fst b = 0 at hb
  apply TrivSqZeroExt.ext
  · change TrivSqZeroExt.fst a * TrivSqZeroExt.fst b = 0
    rw [ha, zero_mul]
  · change TrivSqZeroExt.fst a • TrivSqZeroExt.snd b +
      MulOpposite.op (TrivSqZeroExt.fst b) • TrivSqZeroExt.snd a = 0
    rw [ha, hb, MulOpposite.op_zero, zero_smul, zero_smul, add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Formal
