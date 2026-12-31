module

import Mathlib.Basic.ENNReal.BigOperators

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Pairs of equal finite length
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function

open scoped ENNReal

/-- Stone modules of equal finite length. -/
structure Tie (E : Point) (X Y : Type)
    [AddCommGroup X] [Module E.R X]
    [AddCommGroup Y] [Module E.R Y] : Prop where
  left : E.Stone X
  right : E.Stone Y
  finite : E.length X ≠ ∞
  length : E.length X = E.length Y

namespace Tie

variable {E : Point} {X X' Y Y' Z : Type}
  [AddCommGroup X] [Module E.R X]
  [AddCommGroup X'] [Module E.R X']
  [AddCommGroup Y] [Module E.R Y]
  [AddCommGroup Y'] [Module E.R Y']
  [AddCommGroup Z] [Module E.R Z] (h : Tie E X Y)

include h

theorem symm : Tie E Y X :=
  ⟨h.right, h.left, h.length ▸ h.finite, h.length.symm⟩

theorem congr (x : X ≃ₗ[E.R] X') (y : Y ≃ₗ[E.R] Y') : Tie E X' Y' where
  left := h.left.of_bijective (E.equivar_linearMap x.symm) x.symm.bijective
  right := h.right.of_bijective (E.equivar_linearMap y.symm) y.symm.bijective
  finite := by rw [← E.length_equiv x]; exact h.finite
  length := by rw [← E.length_equiv x, ← E.length_equiv y, h.length]


theorem pow (ι : Type) [Fintype ι] : Tie E (ι → X) (ι → Y) where
  left := Point.Stone.pi fun _ => h.left
  right := Point.Stone.pi fun _ => h.right
  finite := by rw [E.length_pi]; exact ENNReal.sum_ne_top.mpr fun _ _ => h.finite
  length := by rw [E.length_pi, E.length_pi, h.length]

/-- Schröder–Bernstein for a span between tied modules. The third module need
not be assumed Stone. -/
theorem force (f : Z →ₗ[E.R] X) (g : Z →ₗ[E.R] Y)
    (hf : Injective f) (hg : Surjective g) :
    Surjective f ∧ Injective g := by
  have hl : E.length Z = E.length X := le_antisymm
    (E.length_le_of_injective f hf)
    (h.length.trans_le (E.length_le_of_surjective g hg))
  have hk : E.length g.ker = 0 := by
    apply (ENNReal.add_right_inj h.symm.finite).mp
    rw [E.length_surjective g hg, hl, h.length, add_zero]
  have hi : Injective g := by
    have hk' : (g.ker.map f : Set X) ⊆ {0} := by
      apply h.left.reflect E.compact_zero
      rw [← E.length_submodule, ← nonpos_iff_eq_zero]
      exact (E.length_map_le g.ker f).trans hk.le
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply hf
    rw [map_zero]
    exact hk' ⟨z, hz, rfl⟩
  refine ⟨?_, hi⟩
  have hz := h.right.of_bijective (E.equivar_linearMap g) ⟨hi, hg⟩
  have hr := (E.length_range_of_injective f hf).trans hl
  rw [← LinearMap.range_eq_top]
  exact h.left.eq_of_length_le (hz.linear_range f)
    (hr.trans_ne h.finite) le_top (by rw [E.length_top, hr])

end Tie
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
