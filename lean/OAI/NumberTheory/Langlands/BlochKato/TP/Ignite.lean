module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Energized
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pillar
public import OAI.NumberTheory.Langlands.BlochKato.TP.HaveEdgeCosts.TowerAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerPackets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.EdgeCosts.TowerFeasible

/-! # Ignite: the Harbor promise from a starting tower -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open FundamentalCurve ED

public theorem ignite [Serre.Available.{0}] [Peak.Interface]
    [HaveTower] [HaveContact] [HavePrimeDistribution]
    [HaveEdgeCosts] [Studio.TowerPackets]
    [Division] [TorsionData] [TorsionLaws] [Code.Phases] [Code.InfiniteLaws]
    (land : LAND.SafeRegion)
    (tail : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], FiniteContactTail T.K)
    (center : Center.API) (spec : Spec.Support) (pad : Pad.Formation)
    (sp : Spike.SealAPI) (script : Script.API) :
    Energized := by
  obtain ⟨L,hL,hsafe,B,hB,hb⟩ := Pillar.start land
  obtain ⟨T,hT⟩ := HaveTower.valid B
  have := tail T
  have cost := HaveEdgeCosts.costs T
  refine ⟨inferInstance, inferInstance, B, hB, T, hT, cost.valid, cost.packets, ?_⟩
  intro d _ χ hr hs
  obtain ⟨b,E,hm,hp,he,hg⟩ := center L cost hL hb χ hr hs
  exact Pillar.harbor spec pad sp script hsafe hm hp hs he hg

end OAI.NumberTheory.Langlands.BlochKato.TP
