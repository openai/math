module

public import OAI.NumberTheory.Langlands.RankedDegree
import Mathlib.Tactic.Linarith

/-! # P5 Bridge: finite anchor defect

A single submodular defect on pairs of cuts takes care of rank errors
under anchoring, by induction on lattice words. Elementary, in particular
works without lower bounds on pin rank.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

variable {L : Type*} [Lattice L]

/-- Mismatch of two cuts under a shared reading `b`, with budgets `g`. -/
def tension (b g : L → ℝ) (x y : L) : ℝ :=
  g x + g y - 2 * b (x ⊓ y)

theorem tension_submod {b g : L → ℝ} (mb : Monotone b) (sb : Supermodular b)
    (sg : ∀ x y, g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y)
    (x y u v : L) :
    tension b g (x ⊔ u) (y ⊔ v) + tension b g (x ⊓ u) (y ⊓ v) ≤
      tension b g x y + tension b g u v := by
  have h : b ((x ⊓ y) ⊔ (u ⊓ v)) ≤ b ((x ⊔ u) ⊓ (y ⊔ v)) :=
    mb (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
  unfold tension
  rw [inf_inf_inf_comm]
  linarith only [h, sb (x ⊓ y) (u ⊓ v), sg x u, sg y v]

variable [Ranked L] {k : ℝ}

/-- Read `x` with a weighted pin. -/
def ink (w : L) (k : ℝ) (x : L) : ℝ :=
  k * rk (w ⊓ x)

/-- Mismatch of two cuts under a weighted pin, with budgets given by rank. -/
def slack (w : L) (k : ℝ) (x y : L) : ℝ :=
  rk x + rk y - 2 * ink w k (x ⊓ y)

theorem ink_mono (w : L) (hk : 0 ≤ k) : Monotone (ink w k) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_left _ h)) hk

theorem ink_supermod (w : L) (hk : 0 ≤ k) : Supermodular (ink w k) := by
  intro x y
  unfold ink
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hk
  rw [← rk_sup_add_rk_inf (w ⊓ x) (w ⊓ y), inf_inf_inf_comm, inf_idem]
  exact add_le_add (rk_mono (le_inf (sup_le inf_le_left inf_le_left)
    (sup_le_sup inf_le_right inf_le_right))) le_rfl

theorem slack_submod (w : L) (hk : 0 ≤ k) (x y u v : L) :
    slack w k (x ⊔ u) (y ⊔ v) + slack w k (x ⊓ u) (y ⊓ v) ≤ slack w k x y + slack w k u v :=
  tension_submod (ink_mono w hk) (ink_supermod w hk)
    (fun x y => (rk_sup_add_rk_inf x y).le) x y u v

variable {w x y : L}

theorem abs_sub_le_slack (hk : 0 ≤ k) (hx : ink w k x ≤ rk x) (hy : ink w k y ≤ rk y) :
    |rk x - rk y| ≤ slack w k x y := by
  have h : ink w k (x ⊓ y) ≤ _ := ink_mono w hk inf_le_left
  have h' : ink w k (x ⊓ y) ≤ _ := ink_mono w hk inf_le_right
  rw [slack, abs_sub_le_iff]
  constructor <;> linarith

theorem slack_nonneg (hk : 0 ≤ k) (hx : ink w k x ≤ rk x) (hy : ink w k y ≤ rk y) :
    0 ≤ slack w k x y :=
  (abs_nonneg _).trans (abs_sub_le_slack hk hx hy)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
