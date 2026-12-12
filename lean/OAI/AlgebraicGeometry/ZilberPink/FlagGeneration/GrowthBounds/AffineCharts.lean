module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.FunctionAlgebras
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
variable (P : Plain E ι)

instance : HeightBound P.A := (inferInstance : ∀ H : Hall, HeightBound H.A) P.H
instance : BoundedArithmetic P.A := (inferInstance : ∀ H : Hall, BoundedArithmetic H.A) P.H
instance : BoundedScalars P.A := (inferInstance : ∀ H : Hall, BoundedScalars H.A) P.H
instance : BoundedGenerators P.A := (inferInstance : ∀ H : Hall, BoundedGenerators H.A) P.H
