module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDistributionSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.WaveUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveRecover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveRep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveWeight
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Package closure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

universe u

/-- P1 wave:distribution & wave:marginal from `IsSpectrum`. -/
public theorem wavePackage : WavePackage.{u} := by
  have := waveTheory.{u}
  constructor
  intro G _ _ _ _ _ S h hs
  have hw := hs.isLieWave
  have fw := hw.toIsWaveForm
  have formula := Wave.rep_form hw
  exact {
    isLieWave := hw
    formula := formula
    mode := Wave.rep_mode
    specMass := fun X t ht => by
      have b := (Wave.rep_bound hs X).1
      simpa using! ENNReal.toReal_mono (b.measure_singleton_ne_top _) (b.lower t ht)
    specNonzero := fun X => (Wave.rep_bound hs X).2
    cost := hw.cost
    height := fun h => h.hasWaveHeight hw.cost
    unique := fun hL h => WaveTheory.dist_ext hL fw.toIsCentralDistribution
      (fun ρ f hd hc => ((h ρ.urep f hd hc).2.trans (formula ρ.urep f hd hc).2.symm))
    uniqueForm := fun h e => ⟨h.unique_Ω fw e, h.unique_A fw e⟩
    viaHeight := fun h => Wave.recover h fw
    uniqueWeight := fun {X} _ h => Wave.weight_ext (Wave.rep_bound hs X).1 (fun f hd hc =>
      ⟨(h f hd hc).1, sub_right_inj.mp ((h f hd hc).2.symm.trans (formula X f hd hc).2)⟩)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections
