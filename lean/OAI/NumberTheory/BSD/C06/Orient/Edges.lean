module

public import OAI.NumberTheory.BSD.C06.Forge.Scene

/-!
# Standard disjoint edges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Edge

variable (c : Color)

/-- A standard edge of color c. -/
def base : Edge := (fresh c ∅).choose

theorem base_color : (base c).a.color = c :=
  (fresh c ∅).choose_spec.1

def stdRename : Axis → Axis := off (base c).scope (base c).scope

theorem renames : Renames (base c).scope (stdRename c) :=
  off_renames _ _

/-- Standard second edge, same color. -/
def twin : Edge := (base c).map (stdRename c) (renames c)

theorem twin_color : (twin c).a.color = c :=
  ((renames c).color _ (base c).a_mem).trans (base_color c)

theorem twin_scope : (twin c).scope = (base c).scope.image (stdRename c) :=
  scope_map _ _

theorem base_twin_disjoint : Disjoint (base c).scope (twin c).scope := by
  rw [twin_scope]
  exact (off_disjoint _ _).symm

end OAI.NumberTheory.BSD.C06.Edge
