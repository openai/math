module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Limit
public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-!
# Archimedean cutoff law for unitary parameters
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open NumberTheory.Langlands

open scoped ComplexConjugate

/-- Archimedean clause of P2's character theorem, P3 §27. -/
class ShiftLaw : Prop where
  positive (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (E : URep.Class (LocalWeil K)) :
    PositiveLimit (fun w => conj (E.char w)) E.toParam.shifts
  full (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (E : URep.Class (LocalWeil K)) :
    FullLimit (fun w => conj (E.char w)) E.toParam.shifts

end OAI.ArithmeticGeometry.Langlands.ArchKernel
