module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoFinish
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Assembly

/-!
# Z closure

Assumes API classes listed (discharged at global assembly).
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open NumberTheory.Langlands.AG

theorem geoAPI [Grass.API] (K : Type) [Field K] [IsAlgClosed K] : GeoAPI K := by
  exact Geo.finish

theorem lefschetzAPI [Grass.API] [TestChartAPI] [CartierAPI] : LefschetzAPI := by
  constructor
  intros
  exact EtaleLaws.lefschetz (geoAPI _).toGeometry ‹_› ‹_› ‹_›

theorem comparisonAPI [Grass.API] [TestChartAPI] [CartierAPI] : ComparisonAPI := by
  constructor
  intros
  exact compared (geoAPI _).toGeometry ‹_› ‹_› ‹_› ‹_›

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
