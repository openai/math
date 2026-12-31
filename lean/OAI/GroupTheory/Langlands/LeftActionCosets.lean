module

public import Mathlib.GroupTheory.Coset.Defs

/-!
# Cosets modulo left action
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands

variable {G : Type*} [Group G]

/-- When modelling H\G by the type G/H, the quotient map (for H acting on the left). -/
def leftMk (H : Subgroup G) (g : G) : G ⧸ H := (g⁻¹ : G)

variable {H : Subgroup G}

/-- A section (not necessarily measurable). -/
noncomputable def leftOut (q : G ⧸ H) : G := q.out⁻¹

@[simp] theorem leftMk_leftOut (q : G ⧸ H) : leftMk H (leftOut q) = q := by
  rw [leftMk, leftOut, inv_inv]
  exact Quotient.out_eq q

theorem leftMk_surjective (H : Subgroup G) : Function.Surjective (leftMk H) :=
  fun q ↦ ⟨_, leftMk_leftOut q⟩

theorem leftMk_eq {a b : G} :
    leftMk H a = leftMk H b ↔ a * b⁻¹ ∈ H := by
  rw [leftMk, leftMk, QuotientGroup.eq, inv_inv]

theorem leftMk_eq_iff {a b : G} :
    leftMk H a = leftMk H b ↔ ∃ h : H, (h : G) * b = a := by
  rw [leftMk_eq]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, inv_mul_cancel_right ..⟩,
    by rintro ⟨h, rfl⟩; simp⟩

@[simp] theorem leftMk_mul (h : H) (g : G) :
    leftMk H ((h : G) * g) = leftMk H g :=
  leftMk_eq_iff.mpr ⟨h, rfl⟩

theorem leftOut_leftMk {E : Type*} (f : G → E)
    (hf : ∀ (h : H) (g : G), f ((h : G) * g) = f g) (g : G) :
    f (leftOut (leftMk H g)) = f g := by
  obtain ⟨h, hh⟩ := leftMk_eq_iff.mp (leftMk_leftOut (leftMk H g))
  rw [← hh, hf]

end OAI.GroupTheory.Langlands
