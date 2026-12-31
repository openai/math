module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSymm

/-!
# Triangles at three distinct axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Guard-depth condition for two seams sharing an axis, with target seam joining
the other two axes. Positive depths only. All in absolute units. -/
def Triad (a b f : Seam G) : Prop :=
  ∀ x y z, 0 < a (x * y⁻¹) → 0 < b (x * z⁻¹) →
    exp x.1.toAdd * (a (x * y⁻¹) + b (x * z⁻¹)) ≤ exp y.1.toAdd * f (y * z⁻¹)

theorem Seam.scale_flip (p : Seam G) (x y : TimeGroup G) :
    exp x.1.toAdd * p.flip (x * y⁻¹) = exp y.1.toAdd * p (y * x⁻¹) := by
  rw [p.flip_apply, ← mul_assoc, ← Real.exp_add, mul_inv_rev, inv_inv]
  change exp (x.1.toAdd + -(x.1.toAdd + -y.1.toAdd)) * _ = _
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

theorem Triad.swap {a b f : Seam G} (h : Triad a b f) : Triad b a f.flip := by
  intro x y z hb ha
  rw [f.scale_flip, add_comm]
  exact h _ _ _ ha hb

theorem triad_iff {a b f : Seam G} :
    Triad a b f ↔ ∀ u v, 0 < a u → 0 < b v →
      exp u.1.toAdd * (a u + b v) ≤ f (u⁻¹ * v) := by
  constructor
  · intro h u v hu hv
    simpa [mul_assoc] using h u 1 (v⁻¹ * u) (by simpa) (by simpa [← mul_assoc])
  · intro h x y z hu hv
    have h' := mul_le_mul_of_nonneg_left (h _ _ hu hv) (Real.exp_pos y.1.toAdd).le
    have he : y.1.toAdd + (x * y⁻¹).1.toAdd = x.1.toAdd := by
      change _ + (x.1.toAdd + -y.1.toAdd) = _
      rw [add_comm (x.1.toAdd), ← add_assoc, add_neg_cancel, zero_add]
    rwa [← mul_assoc, ← Real.exp_add, he, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h'

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
