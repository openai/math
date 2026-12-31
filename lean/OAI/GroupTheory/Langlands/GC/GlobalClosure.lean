module

public import OAI.GroupTheory.Langlands.Global
import OAI.GroupTheory.Langlands.GC.Euler
import OAI.GroupTheory.Langlands.GC.LocalClosure
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.Duality.EulerLocal
import OAI.NumberTheory.Langlands.Duality.DevClosure
import OAI.GroupTheory.Langlands.GC.Sampling
import OAI.NumberTheory.Langlands.CFT.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureIndex
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.Duality.EulerClosure

/-!
# Global closure
-/

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

public theorem globalPT : GlobalPT := by
  have := CFT.localFormation
  have := Duality.projectiveDevissage
  have := Duality.localEuler
  have := PNT.indexBound
  have := CFT.brauerInjection
  have := CFT.brauerSum
  have := PNT.frobeniusDensity
  have := sampling
  have := Duality.globalEuler
  have := localPT
  constructor
  intro p _ K _ _ N
  exact eventually_theory p N

end OAI.GroupTheory.Langlands.GC
