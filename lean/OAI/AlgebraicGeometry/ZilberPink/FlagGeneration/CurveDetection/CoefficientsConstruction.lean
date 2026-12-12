module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Reduction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsPunctureConditions
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsLatticeExistence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsBounds

/-!
# From a degeneration to a coefficient family
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

lemma coefficientStep [Tangent.Current] [CocycleExtension] [LogLattice.Kit]
    (hc : Coefficients.CleanExistence) (ha : Coefficients.LegendreExistence) : CoefficientStep := by
  intro S k _ _ V v
  obtain ⟨ι,_,P,D,n,_,_,L,B,t⟩ := CoefficientConstruction.tested hc ha v
  obtain ⟨Q,C,L',B',K,R,h⟩ := t.ready
  exact ⟨ι,Fintype.ofFinite _,Q,C,h.coefficientData v.floor⟩
