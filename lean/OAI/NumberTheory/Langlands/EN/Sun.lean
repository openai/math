module

public import OAI.NumberTheory.Langlands.EN.SunMap.SunDefs
public import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Norm-preserving contractions

Elementary lemmas, including the action along rays.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- Equality in Lipschitz implies preservation of interpolation. -/
lemma interp_of_dist_eq [CAT0 X] [CAT0 Y] (f : X → Y)
    (hf : ∀ a b, dist (f a) (f b) ≤ dist a b)
    {x y} (h : dist (f x) (f y) = dist x y) (t : ℝ) :
    f (interp x y t) = interp (f x) (f y) t := by
  rw [← interp_clamp, ← interp_clamp (f x)]
  have ht : 0 ≤ max 0 (min t 1) := le_max_left ..
  have ht' : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right ..)
  apply eq_interp ht ht'
  · rw [h]; exact (hf _ _).trans_eq (dist_interp_left _ _ ht ht')
  · rw [h]; exact (hf _ _).trans_eq (dist_interp_right _ _ ht ht')

variable [Zero X] [Zero Y]

/-- Dilation under a pointed similarity (squared distances). -/
lemma dilate_of_dist_sq [CAT0Cone X] [CAT0Cone Y] (f : X → Y) (c : ℝ) (h0 : f 0 = 0)
    (hd : ∀ a b, dist (f a) (f b) ^ 2 = c * dist a b ^ 2) (x : X) (r : ℝ) :
    f (dilate r x) = dilate r (f x) := by
  rw [← dilate_clamp r, ← dilate_clamp r (f x)]
  have hr : 0 ≤ max r 0 := le_max_right ..
  have hn (x : X) : dist (f x) 0 ^ 2 = c * dist x 0 ^ 2 := by rw [← h0, hd]
  refine IsRadialPoint.eq ⟨?_, ?_⟩ hr
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg), mul_pow, hn, hn,
      dist_dilate_zero _ hr]
    ring
  · rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg), mul_pow, hd, hn,
      dist_dilate_self _ hr]
    ring

namespace SunMap

variable {Z : Type} [MetricSpace Z] [Zero Z]

@[ext] lemma ext {R S : SunMap X Y} (h : ∀ x, R x = S x) : R = S := by
  cases R; cases S
  congr
  exact funext h

@[simp] lemma id_apply (x : X) : id X x = x := rfl

/-- Composition. -/
def comp (S : SunMap Y Z) (R : SunMap X Y) : SunMap X Z :=
  ⟨fun x => S (R x), fun x => (S.norm _).trans (R.norm x),
    fun _ _ => (S.dist_le ..).trans (R.dist_le ..)⟩

@[simp] lemma comp_apply (S : SunMap Y Z) (R : SunMap X Y) (x : X) :
    S.comp R x = S (R x) := rfl

variable (R : SunMap X Y)

@[simp] lemma map_zero : R 0 = 0 := by rw [← dist_eq_zero, R.norm, dist_self]

lemma lipschitz : LipschitzWith 1 R := .of_dist_le_mul fun x y => by
  rw [NNReal.coe_one, one_mul]
  exact R.dist_le x y

@[fun_prop] lemma continuous : Continuous R := R.lipschitz.continuous

lemma pairing_le (x y : X) : pairing x y ≤ pairing (R x) (R y) := by
  unfold pairing
  rw [R.norm, R.norm]
  linear_combination (pow_le_pow_left₀ dist_nonneg (R.dist_le x y) 2) / 2

lemma map_interp_zero [CAT0 X] [CAT0 Y] (x : X) (t : ℝ) :
    R (interp 0 x t) = interp 0 (R x) t := by
  have h : dist (R 0) (R x) = dist 0 x := by rw [R.map_zero, dist_comm, R.norm, dist_comm]
  rw [interp_of_dist_eq R R.dist_le h, R.map_zero]

variable [CAT0Cone X] {r s : ℝ}

lemma dist_map_dilate_zero (x : X) (hr : 0 ≤ r) : dist (R (dilate r x)) 0 = r * dist x 0 :=
  (R.norm _).trans (dist_dilate_zero _ hr)

lemma dist_map_dilate_dilate (x : X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (R (dilate r x)) (R (dilate s x)) = |r - s| * dist x 0 := by
  apply le_antisymm ((R.dist_le _ _).trans_eq (dist_dilate_dilate _ hr hs))
  have h := abs_dist_sub_le (R (dilate r x)) (R (dilate s x)) 0
  rwa [R.dist_map_dilate_zero _ hr, R.dist_map_dilate_zero _ hs, ← sub_mul, abs_mul,
    abs_of_nonneg dist_nonneg] at h

lemma isRadialPoint_map_dilate (x : X) (hr : 0 ≤ r) :
    IsRadialPoint (R x) r (R (dilate r x)) := by
  rw [IsRadialPoint, R.norm x]
  exact ⟨R.dist_map_dilate_zero _ hr, by simpa using R.dist_map_dilate_dilate x hr zero_le_one⟩

lemma map_dilate [CAT0Cone Y] (x : X) (r : ℝ) : R (dilate r x) = dilate r (R x) := by
  rw [← dilate_clamp r, ← dilate_clamp r (R x)]
  have hr : 0 ≤ max r 0 := le_max_right ..
  exact (R.isRadialPoint_map_dilate x hr).eq hr

end SunMap
end OAI.NumberTheory.Langlands.EN
