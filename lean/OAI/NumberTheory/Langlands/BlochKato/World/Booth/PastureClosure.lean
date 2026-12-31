module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureAPI
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Fount
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Pasture closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section

theorem pastureAPI : PastureAPI := by
  have := Section.Fam.SweepAPI.proved
  have := LMS.jTheory.{0}
  open scoped Section.Closed in exact pastureAux

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
