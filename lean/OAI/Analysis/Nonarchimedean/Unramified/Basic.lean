module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Unramified extensions inside a common normed field

The scoped algebra and tower instances use inclusions supplied by `Fact (D ≤ M)`.
A finite Galois extension is an unramified level here when each nonidentity
automorphism moves some integral element by distance one.
-/

@[expose] public section

namespace OAI.Analysis.Nonarchimedean.Unramified

section
variable {Z : Type*} [Field Z]
variable (D M N : Subfield Z) [Fact (D ≤ M)]

scoped instance (priority := low) subfieldAlgebra : Algebra D M :=
  (Subfield.inclusion Fact.out).toAlgebra

theorem algebraMap_subfield_eq_inclusion :
    algebraMap D M = Subfield.inclusion Fact.out := rfl

theorem coe_algebraMap_subfield (x : D) : (algebraMap D M x : Z) = x := rfl

scoped instance (priority := low) subfieldTower : IsScalarTower D M Z :=
  .of_algebraMap_eq fun _ => rfl

scoped instance (priority := low) subfieldTower_of_le [Fact (M ≤ N)] [Fact (D ≤ N)] :
    IsScalarTower D M N :=
  .of_algebraMap_eq fun _ => rfl

end

section
variable {Z : Type*} [NormedField Z]
variable (D M : Subfield Z)

scoped instance (priority := low) : NormedAlgebra D Z where
  toAlgebra := inferInstance
  norm_smul_le x y := norm_mul_le (x : Z) y

scoped instance (priority := low) [Fact (D ≤ M)] : NormedAlgebra D M where
  toAlgebra := subfieldAlgebra D M
  norm_smul_le x y := norm_mul_le (x : Z) y

end

variable {Z : Type*} [NormedField Z]

/-- A finite Galois extension inside `Z` whose automorphisms are distinguished
on the residue field. For a complete ultrametric base they act isometrically. -/
structure IsLevel (D M : Subfield Z) [Fact (D ≤ M)] : Prop where
  finite : FiniteDimensional D M
  galois : IsGalois D M
  faithful_on_residue (σ : Gal(M/D)) (hne : σ ≠ 1) : ∃ x : M, ‖x‖ ≤ 1 ∧ ‖σ x - x‖ = 1

/-- Lands in a finite unramified level (see `IsLevel`). -/
def InLevel {C : Type*} [Field C] (D : Subfield Z) (σ : C →+* Z) : Prop :=
  ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧ ∀ x, σ x ∈ M

end OAI.Analysis.Nonarchimedean.Unramified
