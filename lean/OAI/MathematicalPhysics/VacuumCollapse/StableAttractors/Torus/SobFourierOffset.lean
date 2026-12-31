module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale

/-! Definitions for `OffsetAPI`, the Sobolev scale with offset. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ}

def wtR (R : ℝ) (k : Z d) : ℝ := brR (max 1 R) (lat k)

theorem wtR_neg (R : ℝ) (k : Z d) : wtR R (-k) = wtR R k := by
  rw [wtR, lat_neg, brR_neg]; rfl

theorem one_le_wtR (R : ℝ) (k : Z d) : 1 ≤ wtR R k := by
  rw [wtR, brR, Real.one_le_sqrt]
  refine (one_le_pow₀ (le_max_left (1 : ℝ) R)).trans (le_add_of_nonneg_right ?_)
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Sobolev scale with offset `max 1 R`. -/
abbrev torR (d : ℕ) (R : ℝ) : HScale (D d) :=
  HScale.seq (wtR R) Neg.neg (one_le_wtR R) neg_neg (wtR_neg R)

theorem wtR_one : wtR (d := d) 1 = wt := by
  funext k; rw [wtR, max_self]; rfl

theorem torR_one (d : ℕ) : torR d 1 = tor d := by
  unfold torR tor
  congr 1
  exact wtR_one

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
