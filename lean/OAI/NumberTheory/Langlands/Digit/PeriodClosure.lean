module

public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.PeriodProof.EverySlit
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-! # Closure of PeriodAPI -/

public section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

theorem periodAPI : PeriodAPI := by
  let := api
  refine { facts := ?_, maps := fun _ _ _ _ _ _ _ _ _ _ => PeriodProof.maps }
  intro p _ D _ _ _
  apply PeriodProof.facts
  intro j X Y _ _
  have comap : (frobRaw j Y).comap (PeriodProof.lin j) = Y :=
    Submodule.ext fun _ => PeriodProof.locFrob_mem
  rw [boxGap, PeriodProof.eq_map, boxOut_map_phi, comap, ENNReal.toReal_mul]
  cases j <;> simp [boxGap]

end OAI.NumberTheory.Langlands.Digit
