module

public import OAI.AlgebraicGeometry.Langlands.Betti.SmoothMV.VAPI
import OAI.AlgebraicGeometry.Langlands.Betti.Boom.Chorus
import OAI.AlgebraicGeometry.Langlands.Betti.Boom.Central
import OAI.AlgebraicGeometry.Langlands.Betti.Near

/-! Compact MV results, unconditional. -/

namespace OAI.AlgebraicGeometry.Langlands.Betti

public theorem smoothMV : SmoothMV := by
  exact ⟨localExact, fun hf hg hh => Boom.kunneth hf hg hh,
    fun h hf _ _ _ e _ _ ha hb => Boom.central h hf e ha hb⟩

end OAI.AlgebraicGeometry.Langlands.Betti
