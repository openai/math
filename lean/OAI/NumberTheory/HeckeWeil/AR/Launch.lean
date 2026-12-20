module

public import OAI.NumberTheory.HeckeWeil.AR.Charge

/-!
# Solar launch

Use a solar map to flow from a target point in a given source direction.
In particular a contraction as function of direction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X Y : Type*}

namespace IsSolar

variable [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)

/-- Fire a ray from y with velocity determined by x. -/
def launch (y : Y) (x : X) : Y := flow (hR.dir x) y 1

lemma dist_launch_self (y : Y) (x : X) : dist (hR.launch y x) y = AR.size x := by
  rw [launch, dist_flow_self _ _ zero_le_one, hR.speed, one_mul]

lemma charge_launch (y : Y) (x : X) :
    charge R x (hR.launch y x) = charge R x y + AR.size x ^ 2 := by
  rw [launch, hR.charge_flow _ _ zero_le_one, one_mul]

lemma launch_evi (y : Y) (x : X) (z : Y) :
    dist (hR.launch y x) z ^ 2 ≤
      dist y z ^ 2 + 2 * (charge R x y - charge R x z) + AR.size x ^ 2 := by
  simpa only [hR.speed, hR.rayPair_dir, mul_one, one_mul, launch] using
    dist_sq_flow_le (hR.dir x) y z zero_le_one

lemma dist_launch (y : Y) (x w : X) : dist (hR.launch y x) (hR.launch y w) ≤ dist x w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  apply (hR.launch_evi ..).trans
  rw [dist_comm, hR.dist_launch_self, dist_sq_eq]
  unfold launch
  linarith [hR.charge_flow_ge x w y zero_le_one]

lemma launch_dil (y : Y) (x : X) (s : ℝ) :
    hR.launch y (dil s x) = flow (hR.dir x) y s := by
  rcases le_total s 0 with h | h
  · rw [flow_nonpos _ _ h, ← dist_eq_zero, hR.dist_launch_self, dil_nonpos h, size_zero]
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm ((hR.launch_evi ..).trans _) (sq_nonneg _)
  rw [dist_comm, dist_flow_self _ _ h, hR.speed, hR.charge_dil h, hR.charge_dil h,
    hR.charge_flow _ _ h, size_dil h]
  exact le_of_eq (by ring)

lemma launch_approx (w x : X) :
    dist (hR.launch (R w) x) (R (cadd x w)) ^ 2 ≤
      2 * (charge R x (R w) - pair x w) := by
  have k := hR.pair_le_charge x (cadd x w)
  rw [pair_comm, pair_cadd_left] at k
  have g := pow_le_pow_left₀ dist_nonneg (hR.dist_le (cadd x w) w) 2
  rw [dist_cadd_right, dist_comm] at g
  apply (hR.launch_evi ..).trans
  linarith

end IsSolar

lemma AxialSolar.launch_shift [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
    (y : Y) (x : X) (s : ℝ) :
    hR.launch y (AR.shift x s) = AR.shift (hR.launch y x) s := by
  unfold IsSolar.launch
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow ..)
    ((tendsto_flow ..).shift tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [hR.dir_apply, hR.dir_apply, dil_shift (zero_le_one.trans ht), hR.shift]
  simpa only [shift_zero, mul_zero, zero_add, ← mul_assoc,
    fraction_mul zero_le_one ht, one_mul] using
    chord_shift y (R (dil t x)) 0 (t * s) (fraction 1 t)

end OAI.NumberTheory.HeckeWeil.AR
