module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-- Reduced edges concentrated in strictly negative degrees. -/
def Shape.Negative (K : Shape) : Prop :=
  ∀ ⦃i j : K.Obj⦄ ⦃d : ℤ⦄ ⦃a : K.edge i j⦄, Deg d a → K.eps a = 0 → a ≠ 0 → d < 0

/-- Cohomological degree range for testing full faithfulness of postcomposition:
all degrees for any shape; an arbitrary initial segment for a negative shape. -/
structure Horizon (K : Shape) (p : ℤ → Prop) : Prop where
  down : ∀ ⦃n m⦄, n ≤ m → p m → p n
  size : (∀ n, p n) ∨ K.Negative

theorem Horizon.all (K : Shape) : Horizon K (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial,.inl fun _ => trivial⟩

theorem Shape.Negative.le {K : Shape} (h : K.Negative) (m : ℤ) : Horizon K (· ≤ m) :=
  ⟨fun _ _ => le_trans,.inr h⟩

end OAI.NumberTheory.Langlands.DG
