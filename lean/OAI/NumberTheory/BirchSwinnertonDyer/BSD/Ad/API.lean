module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Target
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Finish

/-! Global archimedean bridge theorem (Ad A). For the product and bridge
inequalities in `ArchGood`, see `Target.lean` and §§A7–A10 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat

theorem exists_archGood (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ H : TF E (AlgebraicClosure ℚ), ArchGood H := by
  exact Build.result E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
