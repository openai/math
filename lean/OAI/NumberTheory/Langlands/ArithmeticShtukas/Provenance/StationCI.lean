module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel

/-! Countable incompleteness at our stations. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply

theorem station_ci : mainU.CI ∧ batch.CI ∧ Rush.frame.CI := by
  have : mainU.CI := by unfold mainU; infer_instance
  have : Rush.frame.CI := by unfold Rush.frame UFrame.bindConst; infer_instance
  have : batch.CI := by unfold batch Rush.stage; infer_instance
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
