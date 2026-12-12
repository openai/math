module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Reduction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.UniformPeriods
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitDetection
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitBounds

/-!
# Detection by the limit of a twisted family
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open CollisionLimit

theorem limitStep [Tangent.Current] [CocycleExtension] [LineCohomology.Rules] [HodgeMetric.Rules] : LimitStep := by
  intro S k _ _ V h
  obtain ⟨E,_,ι,_,B,G,D,j,n,P,a⟩ := h
  obtain ⟨T,W,f⟩ := convolutionFamily_exists a
  let b := HodgeMetric.nearbyMark B
  obtain ⟨a⟩ := slitMarking_exists f.geo b
  let c m := (f.flight m).good.boundaryVariation b
  obtain ⟨u,limitEpi,paid⟩ := f.buttons a c
  obtain ⟨R,center,gen⟩ := garden f.geo
  let : DecidableEq ι := Classical.typeDecidableEq ι
  exact ⟨E, inferInstance, ι, inferInstance, inferInstance, B,R,b,j,G.u,D.t,
    indices G n,W,c,u,center,f.speed,
    fun m => (f.flight m).finds a (gen (f.flight m)) (limitEpi m) m (f.wide m),
    f.economic,paid⟩
