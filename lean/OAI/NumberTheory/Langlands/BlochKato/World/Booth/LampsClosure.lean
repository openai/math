module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsAPI
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.OrchardBuild
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
import OAI.NumberTheory.Langlands.BlochKato.TransverseClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PastureClosure

/-!
Lamp validity closure. See Climb.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections

theorem World.Booth.lampsAPI : World.Booth.LampsAPI := by
  have := World.Booth.pastureAPI
  have := Packet.divisorTheory
  have := transverseAPI
  have := LMS.completionTheory.{0}
  open scoped Section.Closed in exact World.Booth.lampsBuild

end OAI.NumberTheory.Langlands.BlochKato
