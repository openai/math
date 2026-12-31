module

public import OAI.NumberTheory.Langlands.ExReg
import OAI.CategoryTheory.Langlands.CompleteTheorem
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.Covers.CoverRealize

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

theorem exRegAPI : ExRegAPI := proveExRegAPI

end OAI.CategoryTheory.Langlands
