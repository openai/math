module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stitch
import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage.Weave
import OAI.NumberTheory.Langlands.BlochKato.HS.Playback

/-!
# Assemble stitch for SR
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

theorem stitch : Stitch := by
  let := HS.traceAPI
  intro _ _ _ _ _ _ _ _ _ _
  exact Sky.Stage.weave

end OAI.NumberTheory.Langlands.BlochKato.SR
