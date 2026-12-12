module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Affine
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

section
variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]

instance : HeightBound E := affinePrice E

instance : BoundedArithmetic E := (affineSpec E).1

instance : BoundedScalars E := (affineSpec E).2.1

instance : BoundedGenerators E := (affineSpec E).2.2

end

variable (H : Hall)

local instance : Algebra.FiniteType ℚ H.A :=
  Algebra.FiniteType.trans (R := ℚ) (S := H.E) inferInstance inferInstance

instance : HeightBound H.A := affinePrice H.A

instance : BoundedArithmetic H.A := (affineSpec H.A).1

instance : BoundedScalars H.A := (affineSpec H.A).2.1

instance : BoundedGenerators H.A := (affineSpec H.A).2.2
