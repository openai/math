module

public import OAI.NumberTheory.Langlands.Carta.Stamp.API
import OAI.NumberTheory.Langlands.Carta.Stamp.Proof
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Correspondence

/-! Stamp closure. -/

public section

namespace OAI.NumberTheory.Langlands.Carta.Stamp

open GlobalLanglandsGroup RepresentationTheory.Langlands

set_option autoImplicit false

theorem foundation : Foundation := by
  have := localReciprocity
  exact foundation_of_classField

theorem available : Available := by
  intro K _ _ _
  have := localReciprocity
  have := FiniteRS.theory
  have := localTate
  have := BZ.classification K
  have := Closure.finiteLLC
  exact exists_book_of_local K

theorem books (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    ∃ b : Book K, b.Sealed := by
  obtain ⟨b, hb, -⟩ := available K
  exact ⟨b, hb⟩

theorem ready : Ready := by
  exact @ready_of_ramanujan hasNonarchAdmissibility BZ.classification Closure.ramanujan available

end OAI.NumberTheory.Langlands.Carta.Stamp
