module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.CastAPI
import OAI.NumberTheory.Langlands.BlochKato.Kit.PressCast
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure

/-!
Closure: workshop castability (relative, axis and mixed assembly via paste and slate solarity).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open scoped Section.Closed

attribute [local instance] Section.Fam.SweepAPI.proved stabilizeAPI

theorem castAPI : CastAPI := by
  exact pressCast

end OAI.NumberTheory.Langlands.BlochKato.Kit
