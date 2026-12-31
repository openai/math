module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Defs
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Construction.Formulas

/-!
# Existence of cap operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

theorem exists_package [Division] [TorsionData] [Code.Phases]
    [TorsionLaws] [Code.PhaseLaws] [Code.UnaryLaws] :
    ∃ _ : Quartic, QuarticLaws ∧ Nonempty Package := by
  obtain ⟨q,hq⟩ := exists_quartic
  obtain ⟨_⟩ := Construction.formulas
  exact ⟨q,hq,⟨package⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
