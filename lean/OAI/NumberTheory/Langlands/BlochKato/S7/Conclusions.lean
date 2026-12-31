module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
public import OAI.NumberTheory.Langlands.BlochKato.S7.Suite
import OAI.NumberTheory.Langlands.BlochKato.S7.Shield
import OAI.NumberTheory.Langlands.BlochKato.S7.Package
import OAI.NumberTheory.Langlands.BlochKato.Joint.Visibility
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Section
open scoped Section.Closed

theorem conclusions {D : DivSys} (F : Fam D) [F.Sound] : Suite F := by
  intro M a b ha hb
  refine package M ha hb ?_
  intro hm
  refine recovery_of_stage ?_ hm ha hb
  intro x y P
  exact P.dispatch.stages

end OAI.NumberTheory.Langlands.BlochKato.S7
