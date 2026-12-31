module

public import OAI.GroupTheory.Langlands.GC.Local
import OAI.GroupTheory.Langlands.GC.LocalProof.ArithTheory
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.Duality.EulerLocal
import OAI.NumberTheory.Langlands.Duality.DevClosure

/-!
# Local closure
-/

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

public theorem localPT : LocalPT := by
  have := CFT.localFormation
  have := Duality.projectiveDevissage
  have := Duality.localEuler
  constructor
  intro p _ K _ _
  exact ⟨LocalProof.theory K p⟩

end OAI.GroupTheory.Langlands.GC
