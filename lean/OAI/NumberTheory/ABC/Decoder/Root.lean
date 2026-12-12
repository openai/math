module

public import OAI.NumberTheory.ABC.Decoder.GroupDefs

/-!
# Steps and root decompositions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

namespace Root

variable {s : ℕ}

@[simp] theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl

@[simp] theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl

@[simp] theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]

@[simp] theorem top_i [NeZero s] : (top s).i = 0 := rfl

@[simp] theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl

@[simp] theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]

theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt

theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)

theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf

/-- Indexing a decomposition into two positive roots. -/
abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}

def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩

def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩

theorem card_mid_le (r : Root s) : Fintype.card r.Mid ≤ s + 1 := by
  simpa using Fintype.card_le_of_injective (fun k : r.Mid => k.val) Subtype.val_injective

@[simp] theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl

@[simp] theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl

@[simp] theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl

@[simp] theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl

theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega

theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega

theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega

end Root

end OAI.NumberTheory.ABC.Decoder
