module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Flat triangles

Equality in CAT(0) comparison along one segment passes to the other sides.
Cf. Paper 8: use the triangle inequality (here its
squared form) and compare to first order as t goes to zero.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

lemma CAT0.le_of_le_add_mul {a b : ℝ} (c : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ b + t * c) :
    a ≤ b := by
  have ht : Tendsto (fun t => b + t * c) (𝓝[>] 0) (𝓝 b) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const c).const_add b
  exact ge_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
    (fun t ht => h t ht.1 ht.2))

variable {X : Type*} [PseudoMetricSpace X]

lemma dist_eq_of_dist_zero_left {x y : X} (h : dist x y = 0) (z : X) :
    dist x z = dist y z := by
  rw [dist_comm x, dist_comm y]
  exact PseudoMetricSpace.dist_eq_of_dist_zero _ h

/-- Equality in the CAT(0) comparison along a whole segment. -/
def FlatTriangle (x y z : X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    dist (interp x y t) z ^ 2 =
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2

namespace FlatTriangle

variable [CAT0 X] {x y z : X}

lemma swap_left (h : FlatTriangle x y z) : FlatTriangle y x z := by
  intro t ht ht'
  have hk := (comparison_interp y x ht ht').symm
  have hs := sub_nonneg.mpr ht'
  have hs' := sub_le_self (1 : ℝ) ht
  have h0 := dist_interp_eq_zero hs hs' (hk.dist_left hs hs').le (hk.dist_right hs hs').le
  rw [dist_eq_of_dist_zero_left h0, h _ hs hs', dist_comm y x]
  ring

lemma swap_right (h : FlatTriangle x y z) : FlatTriangle x z y := by
  intro s hs hs'
  rcases hs'.eq_or_lt with rfl | hs''
  · have h0 := dist_interp_right x z hs le_rfl
    rw [sub_self, zero_mul] at h0
    rw [dist_eq_of_dist_zero_left h0]
    ring
  refine le_antisymm (dist_interp_sq_le x z y hs hs') ?_
  apply CAT0.le_of_le_add_mul ((1 - s) * dist x y ^ 2)
  intro t ht ht'
  -- p on [x,z], q on [x,y]
  let p := interp x z s
  let q := interp x y t
  have hi := dist_interp_sq_le x y p ht.le ht'
  rw [dist_comm x p, dist_interp_left x z hs hs', dist_comm y p] at hi
  have lo := (sq_nonneg _).trans (dist_interp_sq_le q z p hs hs')
  rw [dist_comm z p, dist_interp_right x z hs hs', h t ht.le ht'] at lo
  rw [dist_comm z y]
  have hs''' := sub_pos.mpr hs''
  apply (mul_le_mul_iff_right₀ (mul_pos hs''' ht)).mp
  linear_combination lo + (1 - s) * hi

end FlatTriangle

end OAI.NumberTheory.Langlands
