module

public import OAI.NumberTheory.Langlands.EN.FixedBay
public import OAI.NumberTheory.Langlands.EN.Patchbay
import OAI.NumberTheory.Langlands.EN.SortTheorem.SortFinal
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.BayProof

namespace OAI.NumberTheory.Langlands.EN

public theorem FixedBayTheorem.proved : FixedBayTheorem := by
  let := SortTheorem.proved
  let := ultraResults
  exact fixedBayTheorem

public theorem PatchTheorem.proved : PatchTheorem := by
  let := SortTheorem.proved
  let := ultraResults
  exact patchTheorem

end OAI.NumberTheory.Langlands.EN
