module

public import OAI.NumberTheory.Langlands.HilbRep.Proj
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Archimedean admissibility (API)
-/

public section

namespace OAI.NumberTheory.Langlands

class HasArchAdmissibility : Prop where
  admissible {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred) :
    (π.res (MGL.maxK n K)).Admissible

variable [HasArchAdmissibility]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

theorem HilbDual.admissible (π : HilbDual (MGL n K)) :
    (π.rep.res (MGL.maxK n K)).Admissible :=
  HasArchAdmissibility.admissible π.unitary π.irred

end OAI.NumberTheory.Langlands
