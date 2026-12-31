module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityStatement
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityProof
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
# Closure for `NullityStatement`
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open scoped Closed

theorem nullity {D : DivSys} (F : Fam D) [F.Sound] : F.NullityFacts := by
  exact F.nullityFacts

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
