module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Fourth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SplitBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Vanishing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.PlantExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.ChartStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Comparison

/-!
# Early Ports theorem
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports

public theorem morning (B : Basin) {A} (h : Hosts B A) :
    Morning (machine B) (archive B) A pantry (AnchorImpl.moorings B) compass
      (WaterProof.currents B.toContext) (offsets B) where
  calibration := B.degree_gm_zero
  toFoundation := foundation B h
  vanishing := WaterProof.vanishesOn B (plant_exact B)
  step := P6.Translate.chartStep B
  samples := P6.SampleSpec.comparison B

public theorem applies_early : Applies AtEarly := by
  intro B A h
  exact ⟨_,_,_,_,_,morning B h⟩

public theorem early : Early :=
  applies_early.event

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
