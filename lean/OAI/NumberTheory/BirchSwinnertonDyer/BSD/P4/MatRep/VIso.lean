module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.CRepIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep

/-!
# Representations on rational coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open CategoryTheory BSD.Common
open scoped Matrix Kronecker TensorProduct ModuleTop

variable {p : Nat.Primes} {G ι κ : Type}
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (X : MatRep ℤ_[p] G ι) (Y : MatRep ℤ_[p] G κ)

-- Also supplied elsewhere; kept here for API stability.
instance (p : ℕ) [Fact p.Prime] : ContinuousSMul ℤ_[p] ℚ_[p] :=
  continuousSMul_of_algebraMap _ _ continuous_subtype_val

/-- Extension of scalars. -/
def VIso : X.toCRep.baseChange ℚ_[p] ≅ X.V :=
  X.baseChangeIso ℚ_[p]

lemma VIso_hom :
    X.VIso.hom.hom = (Column.baseChange ℤ_[p] ℚ_[p] ι).toLinearMap := rfl

lemma VIso_hom_tmul (s : ℚ_[p]) (x : ι → ℤ_[p]) :
    X.VIso.hom (s ⊗ₜ[ℤ_[p]] x) = s • (algebraMap ℤ_[p] ℚ_[p] ∘ x) :=
  Column.baseChange_tmul s x

/-- Tensor products. -/
def VTensorIso : X.V.tensor Y.V ≅ (X.tensor Y).V :=
  X.rational.tensorIso Y.rational ≪≫ isoOfEq (X.rational_tensor Y).symm

lemma VTensorIso_hom :
    (X.VTensorIso Y).hom.hom = (Column.tensorEquiv ℚ_[p] ι κ).toLinearMap := rfl

lemma VTensorIso_hom_tmul (x : ι → ℚ_[p]) (y : κ → ℚ_[p]) :
    (X.VTensorIso Y).hom (x ⊗ₜ[ℚ_[p]] y) = Column.kron x y := rfl

variable [IsTopologicalGroup G]

/-- Duals. -/
def VDualIso : X.V.dual ≅ X.dual.V :=
  X.rational.dualIso ≪≫ isoOfEq X.rational_dual.symm

lemma VDualIso_hom :
    X.VDualIso.hom.hom = (dotProductEquiv ℚ_[p] ι).symm.toLinearMap := rfl

lemma VDualIso_inv_apply (x y : ι → ℚ_[p]) :
    X.VDualIso.inv.hom x y = x ⬝ᵥ y := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
