module

public import OAI.NumberTheory.Langlands.ED.Physical.Available
public import OAI.NumberTheory.Langlands.ED.Standard
public import OAI.NumberTheory.Langlands.ED.Physical.Reading
import OAI.NumberTheory.Langlands.ED.Physical.Rocket
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ED.SkewAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Finale
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.ED.AnomalyProof
import OAI.NumberTheory.Langlands.ED.Physical.Stations.Find
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.TransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal

public section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open FundamentalCurve
open scoped Standard

theorem stations : Stations := by
  have _ := anomalyAPI
  have _ := HaveTower.proved
  have _ := haveWave
  intro B _
  obtain ⟨T,hT⟩ := HaveTower.valid B
  let r : LieQuotient T.K := ⊥
  have hm := Tower.Valid.level r
  obtain ⟨nt,⟨_,_,run⟩,sp,out⟩ := WindUp.finale hm
  exact rocket hm (sp true) (out run.toUnitPhase true)

theorem available : Available := by
  have _ := Arith.separationTransport
  have _ := OC.transport
  have _ := OC.baseAPI
  have _ := Arith.ExistsECAPI.proved
  exact stations.available

/-- Probe readings in the Paper 2 standing arithmetic. -/
theorem readings (B : Langlands.Base) [B.Valid] :
    let s := B.heightScalar
    s.Valid ∧ s.IsSkew s.skew ∧
    (∃ p, Probes s p) ∧ (∀ p, Probes s p → ∃ t, Reading s p t) := by
  have _ := SkewAPI.proof
  have v := B.heightScalar_valid
  obtain ⟨p,_,g⟩ := stations B
  exact ⟨v,SkewAPI.isSkew v,⟨p,g.probes v⟩,fun _ => Probes.read v⟩

end OAI.NumberTheory.Langlands.ED.Physical
