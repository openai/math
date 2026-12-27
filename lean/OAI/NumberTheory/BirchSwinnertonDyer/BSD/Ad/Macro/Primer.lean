module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.FrameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Diamond

/-!
Priming diamond and heat estimates to start grid propagation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro

public theorem exists_primer :
    ∃ P > (0 : ℝ), ∀ {I : Type} (e : Macro I),
      e.Dy → ∃ M A J, e.Primer P M A J := by
  exact Lit.primer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
