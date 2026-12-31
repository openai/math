module

/-!
# Permute the derivative list into two blocks
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {α : Type _} {β : Type _}

theorem perm_join (w : List (α ⊕ β)) :
    w.Perm ((w.filterMap Sum.getLeft?).map Sum.inl ++
      (w.filterMap Sum.getRight?).map Sum.inr) := /-impl-/ by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i with
    | inl j => simpa [List.filterMap_cons] using ih
    | inr j => simpa [List.filterMap_cons] using (ih.cons (.inr j)).trans List.perm_middle.symm

theorem perm_join' (w : List (α ⊕ β)) :
    w.Perm ((w.filterMap Sum.getRight?).map Sum.inr ++
      (w.filterMap Sum.getLeft?).map Sum.inl) := /-impl-/
  (perm_join w).trans List.perm_append_comm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
