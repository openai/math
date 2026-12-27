module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import Mathlib.Analysis.Normed.Algebra.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Multiplicative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Semistable

/-!
# Potential finite-height model: proof

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
open CategoryTheory AlgebraicGeometry IsLocalRing

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

public theorem potential_finiteHeight (G : GS F) [G.IsSemiAV]
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      ∃ M : GroupModel (LocalInt E) (G.bc (algebraMap F E)), M.scheme.IsSmooth ∧ M.scheme.FiniteType ∧
        M.scheme.Separated ∧ IsIso M.generic ∧
        (M.scheme.bc (residue _)).FiniteHeight := by
  obtain ⟨K,fd,loc,split⟩ := Splitter.potential_split Ω G
  obtain ⟨D,A,i,p,hs,h⟩ := split.exists_split_extension
  let : NormedAlgebra K Ω := { norm_smul_le := fun x y => (norm_mul (x:Ω) y).le }
  have : IsAlgClosure K Ω :=
    { isAlgClosed := IsAlgClosure.isAlgClosed F
      isAlgebraic := inferInstance }
  obtain ⟨E,fd',loc',t⟩ := A.potential_semistable Ω
  obtain ⟨M,sm,ft,sep,iso,s⟩ := exists_model_split (A.bc _) (h.bc (algebraMap K E)) (hs.split.bc _)
  have := s t
  exact ⟨E.restrictScalars F,FiniteDimensional.trans F K E,loc',M,sm,ft,sep,iso,
    (M.scheme.bc (residue _)).finiteHeight⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
