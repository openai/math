module

public import OAI.NumberTheory.Langlands.AG.VDivNear
import OAI.NumberTheory.Langlands.AG.Parameter.NearLines
import OAI.NumberTheory.Langlands.AG.Parameter.NearSections

/-! # Vertical lines near the special locus: closure -/

namespace OAI.NumberTheory.Langlands.AG

public theorem vNearAPI (k : Type) [CommRing k] : VNearAPI k := by
  exact {
    bijective h := ⟨h.injective,h.surjective⟩
    desc h L _ hs hi := Parameter.ZarNear.desc L hs hi h
  }

end OAI.NumberTheory.Langlands.AG
