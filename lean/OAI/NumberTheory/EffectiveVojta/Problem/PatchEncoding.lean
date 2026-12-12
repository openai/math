module

public import OAI.NumberTheory.EffectiveVojta.Problem

/-!
# The patches and their associated data in an encoding
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Problem

/-- One row of `Encoded`. -/
def Row (P : Problem) (α : P.K) (p : Patch P.π) (r : EqPatch × Packet) : Prop :=
  r.1.Encodes α p ∧
  P.hKD.Realizes P.f p α r.2.1 ∧
  P.hA.Realizes P.f p α r.2.2.1 ∧
  P.contact.Presented α p r.2.2.2

variable {P : Problem} {α : P.K} {u : Input}

theorem Encoded.rows (h : P.Encoded α u) :
    List.Forall₂ (P.Row α) P.patches u.1.2 :=
  h.2.2.2

theorem Encoded.get (h : P.Encoded α u) {i : ℕ} {r}
    (hr : u.1.2[i]? = some r) :
    ∃ p, P.patches[i]? = some p ∧ P.Row α p r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have hj : i < P.patches.length := h.rows.length_eq.symm ▸ hi
  exact ⟨_, List.getElem?_eq_getElem hj, h.rows.get hj hi⟩

theorem Encoded.mem (h : P.Encoded α u) {p} (hp : p ∈ P.patches) :
    ∃ r ∈ u.1.2, P.Row α p r := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hj : i < u.1.2.length := h.rows.length_eq ▸ hi
  exact ⟨_, List.getElem_mem hj, h.rows.get hi hj⟩

end OAI.NumberTheory.EffectiveVojta.Problem
