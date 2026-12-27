module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

/-- Integral two-cut decomposition of the product of two wires,
with the ranks `p` and `q` bounding the respective summands. -/
def Crosses (ι κ : Type*) (p q : ℕ) : Prop := by
  classical
  exact ∃ (a b : ι → κ → Fin p → ℤ) (c d : ι → κ → Fin q → ℤ),
    ∀ i i' j j',
      (if i = i' ∧ j = j' then 1 else 0) =
        (∑ k, a i j k * b i' j' k) + (∑ k, c i j' k * d i' j k)

theorem Crosses.embedding {ι ι' κ κ' : Type*} {p q : ℕ} (h : Crosses ι κ p q)
    (f : ι' ↪ ι) (g : κ' ↪ κ) : Crosses ι' κ' p q := by
  classical
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨(fun i j => a (f i) (g j)), (fun i j => b (f i) (g j)),
    (fun i j => c (f i) (g j)), (fun i j => d (f i) (g j)), fun i i' j j' => by
      simpa using h (f i) (f i') (g j) (g j')⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
