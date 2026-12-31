module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Reel
public import OAI.GroupTheory.Langlands.GC.Detector.Detector
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Measure

/-! Comparison via compact cohomology. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

public theorem api [GC.Detector.Theory] [GC.GlobalPT] : GCXAPI := by
  exact solution

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
