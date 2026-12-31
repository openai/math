module

public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.LocalFieldBasic
import OAI.Analysis.Langlands.NormedFieldIsometries
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-! Isometry of automorphisms in the local setting. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Analysis.Langlands Langlands

open Function

theorem gal_isometry {K L : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    {f : K →+* L} (hf : Isometry f) (g : f.Gal) : Isometry g := by
  let := normedAlgebraOfIsometry f hf
  have := LocalFld.finiteDimensional K L
  exact isometry_of_isAlgebraic ((RingHom.galEquiv (K := K) (L := L)) g).toAlgHom

end OAI.NumberTheory.Langlands.CFT
