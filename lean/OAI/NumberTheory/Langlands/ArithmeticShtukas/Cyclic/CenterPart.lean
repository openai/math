module

public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Half degree

For cycles use this with `wordDim` to take middle dimension; for
correspondences use this with `wordDim A - wordDim B`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

variable {K : Type*} [Semiring K] {V : Type*} [AddCommMonoid V] [Module K V]

/-- Half-degree part, zero for odd degree. -/
def centerPart (S : ℤ → Submodule K V) (d : ℤ) : Submodule K V :=
  if 2 * (d / 2) = d then S (d / 2) else ⊥

variable {S : ℤ → Submodule K V} {d : ℤ} {x : V}

lemma centerPart_even {i : ℤ} (h : 2 * i = d) :
    centerPart S d = S i := by
  simp [centerPart, show d / 2 = i by omega, h]

lemma centerPart_le : centerPart S d ≤ S (d / 2) := by
  unfold centerPart
  split
  · exact le_rfl
  · exact bot_le

lemma mem_centerPart :
    x ∈ centerPart S d ↔ x = 0 ∨ ∃ i : ℤ, 2 * i = d ∧ x ∈ S i := by
  constructor
  · intro h
    unfold centerPart at h
    split at h
    · exact Or.inr ⟨_, ‹_›, h⟩
    · exact Or.inl (Submodule.mem_bot _ |>.mp h)
  · rintro (rfl|⟨i, hi, hx⟩)
    · exact Submodule.zero_mem _
    rwa [centerPart_even hi]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
