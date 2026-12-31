module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
import OAI.NumberTheory.Langlands.Digit.PeriodClosure
import OAI.NumberTheory.Langlands.Digit.CatalystProof.ReadLength
import OAI.NumberTheory.Langlands.Digit.CatalystProof.CatalystHeat

/-! # Closure of CatalystAPI -/

public section

namespace OAI.NumberTheory.Langlands.Digit

theorem catalystAPI : CatalystAPI := by
  let := periodAPI
  exact
    { converter_iff := CatalystProof.convert_iff
      readFacts := fun _ _ _ _ _ _ => CatalystProof.readFacts
      catalystFacts := fun p _ D _ _ _ => by
        let : ReadFacts p D := CatalystProof.readFacts
        exact CatalystProof.catalystFacts }

end OAI.NumberTheory.Langlands.Digit
