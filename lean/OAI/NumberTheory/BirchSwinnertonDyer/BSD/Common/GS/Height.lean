module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import Mathlib.Analysis.Normed.Algebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.HeightImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter.Splitter


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

def GS.HasFiniteHeightModel (G : GS F) : Prop :=
  ∃ M : GroupModel (LocalInt F) G, M.scheme.IsSmooth ∧ M.scheme.FiniteType ∧
    M.scheme.Separated ∧ IsIso M.generic ∧
      (M.scheme.bc (IsLocalRing.residue (LocalInt F))).FiniteHeight

theorem GS.potential_split (G : GS F) [G.IsSemiAV]
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      (G.bc (algebraMap F E)).IsSplitSemiAV := by
  exact Neron.Splitter.potential_split Ω G

theorem GS.potential_finiteHeight (G : GS F) [G.IsSemiAV]
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      (G.bc (algebraMap F E)).HasFiniteHeightModel := by
  exact Neron.Impl.potential_finiteHeight G Ω

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
