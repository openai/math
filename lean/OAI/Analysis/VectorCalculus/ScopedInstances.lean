module

public import OAI.Analysis.VectorCalculus.Definition
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Cached instances

`open scoped FastVector` to use cached instances for vectors and matrices. These are
aliases (reducible for data). The intent is to save repeated instance search, and to favor
certain paths through instance diamonds, in particular when elaborating with continuous
linear maps.

The `𝕜` `cached_action` instances take precedence over their `ℝ` counterparts in case of
overlap (`𝕜 = ℝ`). This helps with alignment e.g. for the module arguments built into the
abbreviation `Mat`, whose definition is generic over `𝕜`.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus.FastVector

variable {m n : ℕ} {𝕜 : Type} [RCLike 𝕜]

cached_group high (V n 𝕜)
cached_action high 𝕜 (V n 𝕜)
cached_action high - 1 ℝ (V n 𝕜)

cached_instances high (V n 𝕜) []
  [CompleteSpace, ProperSpace, FiniteDimensional ℝ, FiniteDimensional 𝕜,
    IsScalarTower 𝕜 𝕜, IsScalarTower ℝ 𝕜,
    SMulCommClass 𝕜 𝕜, SMulCommClass 𝕜 ℝ, SMulCommClass ℝ 𝕜]

local notation "X" => V n 𝕜 →L[𝕜] V m 𝕜

cached_group high X
cached_action high 𝕜 X
cached_action high - 1 ℝ X

cached_instances high X []
  [CompleteSpace, FiniteDimensional 𝕜, IsScalarTower 𝕜 𝕜, IsScalarTower ℝ 𝕜,
    SMulCommClass 𝕜 𝕜, SMulCommClass 𝕜 ℝ, SMulCommClass ℝ 𝕜]

open _root_.MeasureTheory

cached_instances high (V n) [MeasureSpace]
  [BorelSpace, MeasurableAdd₂, MeasurableAdd, MeasurableNeg]

cached_instances high (volume : Measure (V n)) []
  [Measure.IsAddHaarMeasure, Measure.IsAddLeftInvariant, Measure.IsAddRightInvariant,
    IsFiniteMeasureOnCompacts, SFinite]

end VectorCalculus.FastVector

end

end OAI.Analysis
