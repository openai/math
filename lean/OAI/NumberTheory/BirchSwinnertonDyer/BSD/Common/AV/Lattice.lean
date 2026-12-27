module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl

/-!
# Integral Lie lattice

For abelian varieties over ℚ, choose a Néron basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory NumberField Module

variable {K : Type} [Field K]

namespace AV

variable [NumberField K] [Places K] (A : AV K)

private lemma lattice_spec : IsBaseChange ℚ A.integralLieZ.subtype ∧ Module.Finite ℤ A.integralLieZ := by
  exact Neron.Impl.lattice_spec A

lemma isBaseChange_integralLieZ : IsBaseChange ℚ A.integralLieZ.subtype := (lattice_spec A).1

instance : Module.Finite ℤ A.integralLieZ := (lattice_spec A).2

instance : Module.Free ℤ A.integralLieZ := by
  have : IsTorsionFree ℤ A.toGS.Lie := IsTorsionFree.trans_faithfulSMul ℤ ℚ _
  infer_instance

lemma finrank_integralLieZ :
    finrank ℤ A.integralLieZ = finrank ℚ A.toGS.Lie :=
  A.isBaseChange_integralLieZ.finrank_eq.symm

lemma isNeronBasis_basis {ι : Type*} (b : Basis ι ℤ A.integralLieZ) :
    A.IsNeronBasis (A.isBaseChange_integralLieZ.basis b) := by
  unfold IsNeronBasis
  rw [show ⇑(A.isBaseChange_integralLieZ.basis b) = A.integralLieZ.subtype ∘ b
      from funext fun i => A.isBaseChange_integralLieZ.basis_apply b i,
    Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

lemma exists_neronBasis :
    ∃ b : Basis (Fin (finrank ℚ A.toGS.Lie)) ℚ A.toGS.Lie, A.IsNeronBasis b :=
  ⟨_, A.isNeronBasis_basis (finBasisOfFinrankEq _ _ A.finrank_integralLieZ)⟩

def neronBasis (A : AV ℚ) : Basis (Fin A.toGS.dim) ℚ A.toGS.Lie :=
  A.isBaseChange_integralLieZ.basis
    (finBasisOfFinrankEq _ _ (A.finrank_integralLieZ.trans A.toGS.finrank_lie))

lemma neronBasis_spec (A : AV ℚ) : A.IsNeronBasis A.neronBasis :=
  A.isNeronBasis_basis _

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
