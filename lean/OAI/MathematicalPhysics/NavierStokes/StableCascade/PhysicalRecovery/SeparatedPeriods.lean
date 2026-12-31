module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition

/-!
# Families of separated periods

We use an additive subgroup of translations so the same estimates apply on
Euclidean space and on a torus. The trivial subgroup admits every separation.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set
open scoped FastVector


/-- A lower bound on the length of every nonzero period. -/
def Separated (Γ : AddSubgroup R3) (D : ℝ) : Prop :=
  ∀ g : Γ, g ≠ 0 → D ≤ ‖(g : R3)‖

namespace Separated

variable {Γ : AddSubgroup R3} {D : ℝ} (h : Separated Γ D)

theorem bot (D : ℝ) : Separated ⊥ D := by
  intro g ne
  exact (ne (Subtype.ext (AddSubgroup.mem_bot.mp g.property))).elim

include h

theorem mono {D' : ℝ} (le : D' ≤ D) : Separated Γ D' :=
  fun g ne => le.trans (h g ne)

theorem le_dist {g k : Γ} (ne : g ≠ k) : D ≤ dist (g : R3) k := by
  rw [dist_eq_norm]
  exact h (g - k) (sub_ne_zero.mpr ne)

theorem eq_of_dist_lt {g k : Γ} (lt : dist (g : R3) k < D) : g = k :=
  of_not_not (fun ne => lt.not_ge (h.le_dist ne))

theorem eq_of_near {g k : Γ} {x : R3}
    (hg : ‖x - (g : R3)‖ + ‖x - (k : R3)‖ < D) : g = k := by
  apply h.eq_of_dist_lt
  rw [← dist_eq_norm, ← dist_eq_norm] at hg
  exact (dist_triangle_left _ _ x).trans_lt hg

end Separated

namespace Radius

variable (r : Radius) (Γ : AddSubgroup R3)

/-- Reduce modulo the periods, choosing the unique translate below the cap
when one exists. -/
def index (x : R3) : Γ :=
  open Classical in
  if h : ∃ g : Γ, r (x - g) < r.cap then h.choose else 0

/-- Capped radius measured from the nearest copy of the center. -/
def repeated (x : R3) := r (x - r.index Γ x)

theorem repeated_pos (x) : 0 < r.repeated Γ x := r.pos _

theorem repeated_le_cap (x) : r.repeated Γ x ≤ r.cap := r.le_cap _

theorem le_repeated {x : R3} {a : ℝ} (h : ∀ g : Γ, a ≤ r (x - g)) :
    a ≤ r.repeated Γ x := h _

theorem norm_le_of_lt_cap {x : R3} (h : r x < r.cap) : ‖x - r.center‖ ≤ r x := by
  rw [r.eq, min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le]
  exact le_add_of_nonneg_left r.base_pos.le

theorem index_spec {x : R3} (h : ∃ g : Γ, r (x - g) < r.cap) : r.repeated Γ x < r.cap := by
  rw [repeated, index, dite_eq_left h]
  exact h.choose_spec

variable {Γ} (sep : Separated Γ (2 * r.cap))
include sep

theorem index_eq {x : R3} {g : Γ} (hg : r (x - g) < r.cap) : r.index Γ x = g := by
  have hi := r.index_spec Γ ⟨g, hg⟩
  apply sep.eq_of_near (x := x - r.center)
  rw [sub_right_comm x r.center, sub_right_comm x r.center, two_mul]
  exact add_lt_add ((r.norm_le_of_lt_cap hi).trans_lt hi) ((r.norm_le_of_lt_cap hg).trans_lt hg)

theorem repeated_le (x : R3) (g : Γ) : r.repeated Γ x ≤ r (x - g) := by
  rcases eq_or_lt_of_le (r.le_cap (x - g)) with eq | lt
  · rw [eq]
    exact r.repeated_le_cap Γ x
  · rw [repeated, r.index_eq sep lt]

theorem repeated_le_self (x) : r.repeated Γ x ≤ r x := by simpa using r.repeated_le sep x 0

theorem repeated_sub (x : R3) (g : Γ) : r.repeated Γ (x - g) = r.repeated Γ x := by
  apply le_antisymm
  · refine (r.repeated_le sep (x - g) (r.index Γ x - g)).trans_eq ?_
    rw [AddSubgroup.coe_sub, sub_sub_sub_cancel_right]
    rfl
  · refine (r.repeated_le sep x (g + r.index Γ (x - g))).trans_eq ?_
    rw [AddSubgroup.coe_add, ← sub_sub]
    rfl

theorem repeated_center_le (x) : r.repeated Γ r.center ≤ r.repeated Γ x :=
  (r.repeated_le_self sep _).trans (r.center_le _)

theorem repeated_triangle (x y) : r.repeated Γ x ≤ r.repeated Γ y + ‖x - y‖ := by
  let g := r.index Γ y
  have h := r.triangle (x - g) (y - g)
  rw [sub_sub_sub_cancel_right] at h
  exact (r.repeated_le sep x g).trans h

omit sep in
/-- Inside a cell, copies beyond the cap have no effect. -/
theorem repeated_eq_self {D : ℝ} (h : Separated Γ D) (gap : 2 * r.cap ≤ D)
    {x} (near : ‖x - r.center‖ + r.cap ≤ D) : r.repeated Γ x = r x := by
  apply le_antisymm (r.repeated_le_self (h.mono gap) _)
  apply r.le_repeated
  intro g
  rcases eq_or_lt_of_le (r.le_cap (x - g)) with eq | lt
  · rw [eq]
    exact r.le_cap _
  · have small := (r.norm_le_of_lt_cap lt).trans_lt lt
    rw [sub_right_comm] at small
    have zero : g = 0 := h.eq_of_near (x := x - r.center) (by
      simpa only [AddSubgroup.coe_zero, sub_zero] using
        ((add_lt_add_left small ‖x - r.center‖).trans_le (by rwa [add_comm])))
    simp [zero]

theorem repeated_ge_dist {x} (near : ‖x - r.center‖ ≤ r.cap) :
    ‖x - r.center‖ ≤ r.repeated Γ x := by
  rw [r.repeated_eq_self sep le_rfl (by linarith), r.eq]
  exact le_min near (le_add_of_nonneg_left r.base_pos.le)

end Radius

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
