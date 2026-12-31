module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRecipe

/-!
# Inputs of a row

Shared between word combinatorics and beam operations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Row

set_option autoImplicit false

/-- Labels of leaves. -/
def inputs (r : Row) : Finset Addr := Finset.univ.image r.leaf

theorem mem_inputs (r : Row) (a : Addr) : a ∈ r.inputs ↔ ∃ j, r.leaf j = a := by
  simp [inputs]

theorem leaf_mem (r : Row) (j : Fin r.n) : r.leaf j ∈ r.inputs :=
  (r.mem_inputs _).mpr ⟨j, rfl⟩

variable {r : Row} {ins outs : Finset Addr}

theorem WF.inputs_subset (h : r.WF ins outs) : r.inputs ⊆ ins := by
  intro a ha
  obtain ⟨j, rfl⟩ := (r.mem_inputs _).mp ha
  exact h.in_mem j

theorem WF.card_inputs (h : r.WF ins outs) : r.inputs.card = r.n := by
  rw [inputs, Finset.card_image_of_injective _ h.inj, Finset.card_univ, Fintype.card_fin]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Row
