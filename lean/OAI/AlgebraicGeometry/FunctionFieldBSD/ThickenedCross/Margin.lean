module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Tip

/-!
# Fractional horizontal margins

After Frobenius push, different coordinates can differ by one in their
aligned band projections, but in comparisons with the vacuum we have
exactly a multiple of its margin pattern.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

variable {ι₀ ι : Type}

/-- Horizontal margins match, repeated uniformly. -/
def Matching (m₀ : ι₀ → ℤ) (m : ι → ℤ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (e : ι₀ × α ≃ ι), ∀ p, m (e p) = m₀ p.1

/-- Margins in the interval [b, b+1]. -/
def Margins (b : ℕ) (m : ι → ℤ) : Prop :=
  ∀ i, (b : ℤ) ≤ m i ∧ m i ≤ b + 1

variable {b n w : ℕ} {m₀ : ι₀ → ℤ} {m : ι → ℤ}

lemma Margins.fits (h : Margins b m) (hw : b + 1 + n ≤ w) : Fits m n w :=
  ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

lemma Matching.margins (h : Matching m₀ m) (h₀ : Margins b m₀) : Margins b m := by
  obtain ⟨_, _, e, he⟩ := h
  intro i
  obtain ⟨p, rfl⟩ := e.surjective i
  rw [he]
  exact h₀ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
