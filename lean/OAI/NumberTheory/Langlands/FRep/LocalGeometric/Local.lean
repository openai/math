module

public import OAI.NumberTheory.Langlands.FRep
public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.GeoTate

/-!
# Geometric local Galois representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [PeriodRings] {p : ℕ} [Fact p.Prime]

/-- A local Galois representation is geometric if it is continuous, and
in matching residue characteristic is de Rham. -/
structure LocalGeometric (X : FRep (QpBar p) (AbsGal K)) : Prop where
  isContinuous : X.IsContinuous
  dRAdmissible (h : (resChar K).val = p) : X.DRAdmissible (pGal K p h)

end OAI.NumberTheory.Langlands.FRep
