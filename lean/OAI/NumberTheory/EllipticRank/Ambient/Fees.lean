module

public import OAI.NumberTheory.EllipticRank.Ambient.Score
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.EllipticRank.Ambient.Toll
import OAI.NumberTheory.RankCircuits.Analytic.Step
import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Rebate
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.W.Layers
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Complete
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Propagate
import OAI.NumberTheory.RankCircuits.DeskTheory.Bloom
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

public section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp Spectrum

theorem fees [PrismAPI] [WAPI] (host : Hospitality) :
    (∃ K0, 10^12 ≤ K0 ∧ Uniform K0) ∧ PNT.Effective := by
  have hr : RebateStep := by
    intro _ _ _ _ _ _ laws _
    exact WPrism.rebates
  have ha : AnalyticStep := Analytic.analyticStep
  have hg : GateStep := gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  obtain ⟨C,c,g⟩ := hg
  obtain ⟨D,_,f⟩ := Protocols.propagate C c
  let K0 := max (D * 100000000) (10^12)
  have supply (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (i : ∃ x : K, x^2 = -1) {d} (h : ConcertHost K d) :
      Score h.desk.setup K0 ∧ PNT.Effective := by
    have l : Laws h.desk.setup :=
      @Laws.mk _ _ _ _ _ h.estate.probing h.estate.grading h.estate.angular h.estate.sensors
    have r := DeskTheory.Proof.harvest Zeta.basic h.desk.setup
    obtain ⟨a,b⟩ := ha K _ _ l r (hr K _ _ l r)
    obtain ⟨pack,e⟩ := f K i _ _ l r a b (g K _ h.tripods _ l)
    exact ⟨⟨l,r,toll pack ((le_div_iff₀ (by norm_num)).2 (le_max_left ..))⟩,e⟩
  obtain ⟨K,_,_,_,i,_⟩ := Protocols.common_field
  obtain ⟨h⟩ := host K i 1
  exact ⟨⟨K0,le_max_right .., fun F _ _ _ j _ x => (supply F j x).1⟩,(supply K i h).2⟩

end OAI.NumberTheory.EllipticRank.Casting
