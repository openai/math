module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.NumberTheory.Langlands.AG.SpreadAPI

/-! # Sites with charts that spread out -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site

open NumberTheory.Langlands.AG

class Spreading (S : Site) : Prop extends S.Spatial where
  spreads : InvSystem.Spreads ℤ S.Chart

instance [Concrete] [AffineSpreadLaw] : Spreading etale where
  spreads := by
    have : @etale.Chart = @Etale ℤ _ := by
      funext X Y f
      exact propext ⟨Concrete.et, etChart⟩
    rw [this]
    exact AffineSpreadLaw.etale

instance [Concrete] [AffineSpreadLaw] : Spreading zariski where
  spreads := by
    have : @zariski.Chart = @OpenImm ℤ _ := by
      funext X Y f
      exact propext ⟨Concrete.zar, zarChart⟩
    rw [this]
    exact AffineSpreadLaw.openImm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
