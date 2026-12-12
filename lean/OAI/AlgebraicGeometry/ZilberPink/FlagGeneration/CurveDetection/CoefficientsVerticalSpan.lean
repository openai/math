module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsVerticalLoops
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymMonodromy

/-!
# Vertical spanning through the tuple map
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

lemma CoefficientFactors.shining [CocycleExtension] (C : CoefficientFactors A n N) (r) :
    FullVerticalSpan D.out.base (warp C.center C.side r).toArithmeticSystem := by
  refine verticalSpan_of_response ?_ A.loop
  intro x
  exact ((C.rich.response (pass A.main) x).tensor
    (C.clean.rich.response (pass A.pureOut) x)).tensor
      (((C.aux.rich r).response (pass (A.sideOut false)) x).tensor
        ((C.aux.rich r).dual.response (pass (A.sideOut true)) x))
