module

public import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Point set of a closed immersion -/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

lemma QIdeal.Defines.pt_range {I : QIdeal X} {f : Y ⟶ X} (h : I.Defines f) :
    Set.range (ptMap f) = I.vanishing := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using Pt.inductionField with | point K y =>
    rw [ptMap_point, mem_vanishing, (h.mem _).mp ⟨y,rfl⟩]
    exact bot_le
  · intro p
    induction p using Pt.inductionField with | point K x =>
    rw [mem_vanishing]
    intro e
    obtain ⟨y,rfl⟩ := (h.mem x).mpr (bot_unique e)
    exact ⟨_, ptMap_point f y ⊥⟩

end OAI.NumberTheory.Langlands.AG
