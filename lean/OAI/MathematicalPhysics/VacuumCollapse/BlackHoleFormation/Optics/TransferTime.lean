module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalCyl

/-! # Late translation of a conformal cylinder
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

open SmoothBranching
open Kerr
open scoped ContDiff

/-- Add to the temporal coordinate. -/
def later (s : ℝ) (z : V 4) : V 4 := z + tx s 0

variable (s t : ℝ) (z : V 4)

lemma contDiff_later {k : ℕ∞ω} : ContDiff ℝ k (later s) :=
  contDiff_id.add contDiff_const

lemma hasFDerivAt_later :
    HasFDerivAt (later s) (ContinuousLinearMap.id ℝ _) z :=
  (hasFDerivAt_id z).add_const _

lemma later_zero : later 0 z = z := by rw [later, tx_zero_zero, add_zero]

lemma later_add : later (s+t) z = later t (later s z) := by
  rw [later, later, later, add_assoc, ← tx_add, add_zero]

lemma later_neg : later (-s) (later s z) = z := by
  rw [← later_add, add_neg_cancel, later_zero]

lemma later_neg' : later s (later (-s) z) = z := by
  rw [← later_add, neg_add_cancel, later_zero]

lemma time_later : later s z 0 = z 0 + s := rfl

lemma sp_later : sp (later s z) = sp z := by
  rw [later, sp_add, sp_tx, add_zero]

lemma x_later : x (later s z) = x z := by unfold x; rw [sp_later]

lemma ang_later : ang (later s z) = ang z := by unfold ang; rw [sp_later]

lemma later_polar (w : ℝ) (n : V 3) :
    later s (polar t w n) = polar (t+s) w n := by
  rw [later, polar, ← tx_add, add_zero]
  rfl

namespace Cyl

/-- The cylinder in coordinates shifted to a later origin. -/
def shift (c : Cyl) (s : ℝ) : Cyl where
  g := c.g ∘ later s
  w := c.w
  times := (· + s) ⁻¹' c.times

lemma later_mem (c : Cyl) (s : ℝ) (z : V 4) :
    later s z ∈ c.dom ↔ z ∈ (c.shift s).dom := by
  change _ ∈ c.times ∧ _ ↔ _
  rw [x_later]
  exact Iff.rfl

lemma mem_later_neg (c : Cyl) (s : ℝ) (z : V 4) :
    later (-s) z ∈ (c.shift s).dom ↔ z ∈ c.dom := by
  rw [← later_mem, later_neg']

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
