module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.ArithmeticGeometry.Langlands.Sen.Completion
import Mathlib.Analysis.Normed.Field.Dense

/-!
# The completed algebraic closure

`Cp p` is defined using an opaque model, to keep type-comparisons inexpensive.
The field structure, norm, embedding of `QpBar` and Galois action are similarly
opaque; work via the API (`Cp.denseRange`, `Cp.smul_algebraMap`).

We supply the natural algebra structures over `QpBar` and over `ℚ_[p]`. Via
Mathlib this also gives the `K`-algebra structure for intermediate fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]

open ArithmeticGeometry.Langlands.Sen

/-- The completed algebraic closure of `ℚ_[p]`. -/
def Cp : Type :=
  (completionModel (QpBar p) (Gp p)).carrier

namespace Cp

instance : NontriviallyNormedField (Cp p) :=
  (completionModel (QpBar p) (Gp p)).field

instance : CompleteSpace (Cp p) :=
  (completionModel (QpBar p) (Gp p)).complete

instance : NormedAlgebra (QpBar p) (Cp p) :=
  (completionModel (QpBar p) (Gp p)).algebra

/-- Density of the algebraic elements. -/
theorem denseRange : DenseRange (algebraMap (QpBar p) (Cp p)) :=
  (completionModel (QpBar p) (Gp p)).dense

instance : MulSemiringAction (Gp p) (Cp p) :=
  (completionModel (QpBar p) (Gp p)).action

instance : IsIsometricSMul (Gp p) (Cp p) :=
  (completionModel (QpBar p) (Gp p)).isom

/-- The action extends the Galois action. -/
theorem smul_algebraMap (g : Gp p) (x : QpBar p) :
    g • algebraMap _ (Cp p) x = algebraMap _ (Cp p) (g • x) :=
  (completionModel (QpBar p) (Gp p)).smul g x

instance : ContinuousSMul (Gp p) (Cp p) := by
  refine continuousSMul_of_denseRange (denseRange p) fun d ↦ ?_
  simp only [smul_algebraMap]
  exact (continuous_algebraMap _ _).comp (continuous_id.smul continuous_const)

instance : NormedAlgebra ℚ_[p] (Cp p) := by
  letI := Algebra.compHom (Cp p) (algebraMap ℚ_[p] (QpBar p))
  exact {
    norm_smul_le := fun x y ↦ by
      rw [Algebra.smul_def, norm_mul]
      change ‖algebraMap _ _ (algebraMap ℚ_[p] (QpBar p) x)‖ * _ ≤ _
      rw [norm_algebraMap', norm_algebraMap']
  }

instance : IsScalarTower ℚ_[p] (QpBar p) (Cp p) :=
  .of_algebraMap_eq (fun _ ↦ rfl)

@[simp]
theorem smul_algebraMap_base (g : Gp p) (x : ℚ_[p]) :
    g • algebraMap _ (Cp p) x = algebraMap _ (Cp p) x := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (QpBar p), smul_algebraMap]
  exact congrArg _ (g.commutes x)

instance : SMulCommClass (Gp p) ℚ_[p] (Cp p) :=
  ⟨fun g c x ↦ by simp [Algebra.smul_def, smul_mul']⟩

variable (K : IntermediateField ℚ_[p] (QpBar p))

@[simp]
theorem fixing_smul_algebraMap (g : K.fixingSubgroup) (x : K) :
    g • algebraMap _ (Cp p) x = algebraMap _ (Cp p) x := by
  rw [IsScalarTower.algebraMap_apply K (QpBar p)]
  change g.1 • algebraMap _ (Cp p) (x : QpBar p) = _
  rw [smul_algebraMap]
  exact congrArg _ (g.2 x)

instance : SMulCommClass K.fixingSubgroup K (Cp p) :=
  ⟨fun g c x ↦ by
    rw [Algebra.smul_def c x, smul_mul', fixing_smul_algebraMap, Algebra.smul_def c (g • x)]⟩

instance : SMulCommClass ℚ_[p] (Gp p) (Cp p) := .symm _ _ _

instance : SMulCommClass K K.fixingSubgroup (Cp p) := .symm _ _ _

instance : CharZero (Cp p) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective

instance : IsUltrametricDist (Cp p) :=
  IsUltrametricDist.of_normedAlgebra ℚ_[p]

instance : IsAlgClosed (Cp p) :=
  IsAlgClosed.of_denseRange (denseRange p)

end Cp

end OAI.NumberTheory.Langlands
