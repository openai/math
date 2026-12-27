module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KitWork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KitPulses
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Excursions

/-!
# Continuation trial for archimedean plates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4

variable (R : Realization) [R.World] (P : Primary)

lemma kit_laws_low (low : P.Low) : (R.kit P).Laws := by
  exact R.laws_core P low.drWeights

lemma kit_cheapCrop : (R.kit P).CheapCrop := by
  exact R.cheap_core P

lemma kit_pulses_low (low : P.Low) : (R.kit P).Pulses .slow := by
  exact R.kit_pulses_core_low P low

/-- The ordinary continuation trial (04). -/
theorem kit_yields_low (low : P.Low) : (R.kit P).Yields .slow := by
  exact R.yields_core P low.drWeights (R.excursion P) (R.kit_pulses_low P low)

/-- Accelerated continuation, given fast pulse input (05). -/
theorem kit_yields_fast_low (pulse : (R.kit P).Pulses .fast) (low : P.Low) :
    (R.kit P).Yields .fast := by
  exact R.yields_core P low.drWeights (R.excursion P) pulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
