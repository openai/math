module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Finish
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamGentle
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone

/-! Discharge signed rectangle theorem family. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

public theorem haveRect : HaveRect := by
  let := edgeGeometryDone
  apply RR.finish
  intro K _ _ _ _ _ _ _
  exact ⟨Seam.profile_gentle⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
