module

public import OAI.GroupTheory.Langlands.GC.Detector.Detector
import OAI.GroupTheory.Langlands.GC.Supplement
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.Duality.EulerLocal
import OAI.NumberTheory.Langlands.Duality.DevClosure
import OAI.GroupTheory.Langlands.GC.Sampling
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-!
# Detector closure
-/

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

public theorem Detector.theory : Detector.Theory := by
  have := CFT.localFormation
  have := Duality.projectiveDevissage
  have := Duality.localEuler
  have := PNT.indexBound
  have := CFT.brauerInjection
  have := CFT.brauerSum
  have := PNT.frobeniusDensity
  have := sampling
  exact supplement

end OAI.GroupTheory.Langlands.GC
