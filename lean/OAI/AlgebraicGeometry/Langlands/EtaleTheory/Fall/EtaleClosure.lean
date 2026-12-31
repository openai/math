module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.SPBC.Specialize
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Cross
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Wall

/-! # Smooth proper specialization -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

attribute [local instance] etaleCohomology

attribute [local instance]
  concrete Spine.properBC Spine.testChartAPI Spine.cartierAPI Spine.wheelLaws
  Spine.lynFacts Spine.grassAPI

theorem spbc : SPBC := by
  intro R _ _ _ _ K _ _ X Y d hd f y ℓ _ _ i
  obtain ⟨b⟩ := base_local (ℓ := ℓ) (IsLocalRing.residue R)
  exact isoPull b
    (fun K _ _ => (Spine.geoAPI K).toGeometry)
    (fun X _ => wall Spine.garden (fun K _ _ => (Spine.geoAPI K).diagonalCenter) X) hd y i

theorem comparison [FiniteDimensionality] : Comparison := by
  exact spbc.comparison

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
