module

public import OAI.NumberTheory.Langlands.AG.GD.Extraction
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.GD.FrameExtraction
import OAI.NumberTheory.Langlands.AG.ExtensionClosure

/-! # Closure for extraction criterion -/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

theorem extractionAPI (k : Type) [Field k] [ChartDimAPI k] [AmpleAPI] : ExtractionAPI k := by
  have := extensionAPI
  constructor
  intro p _ _ _ X Y G hb f Γ _ P hv
  exact P.rich_lemma hb p hv

end OAI.NumberTheory.Langlands.AG.GD
