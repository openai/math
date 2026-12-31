module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.WaterEmbed
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Tide
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure

/-!
# Water closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section

theorem waterAPI : WaterAPI := by
  have := Section.Fam.SweepAPI.proved
  have := LMS.jTheory.{0}
  have := stabilizeAPI
  open scoped Section.Closed in exact waterAux

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
