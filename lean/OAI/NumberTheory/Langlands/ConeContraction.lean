module

public import OAI.NumberTheory.Langlands.ConeLine
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous contractions

As in Paper 7 Lemmas eff:13:Pairing, eff:13:Line etc.
-/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

section

variable {X Y : Type*} [PseudoMetricSpace X] [CAT0 X] [PseudoMetricSpace Y] [CAT0 Y] {f : X → Y}

/-- Midpoint rigidity, quantitative. -/
lemma map_interp_error (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (f (interp x y t)) (interp (f x) (f y) t) ^ 2 ≤
      t * (1 - t) * (dist x y ^ 2 - dist (f x) (f y) ^ 2) :=
  dist_interp_sq_le_of_le ht ht'
    ((hf _ _).trans_eq (dist_interp_left x y ht ht'))
    ((hf _ _).trans_eq (dist_interp_right x y ht ht'))

end

lemma map_interp_of_dist_eq {X Y : Type*} [PseudoMetricSpace X] [CAT0 X]
    [MetricSpace Y] [CAT0 Y] {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {x y : X} (he : dist (f x) (f y) = dist x y) (t : ℝ) :
    f (interp x y t) = interp (f x) (f y) t := by
  have h := map_interp_error hf x y (le_max_left 0 (min t 1))
    (max_le zero_le_one (min_le_right _ _))
  rw [interp_clamp, interp_clamp, he, sub_self, mul_zero] at h
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

namespace ConeContraction

section

variable {X Y Z : Type*} [Dist X] [Zero X] [Dist Y] [Zero Y] [Dist Z] [Zero Z]

lemma id : ConeContraction (id : X → X) := ⟨fun _ _ => le_rfl, fun _ _ => rfl⟩

lemma comp {f : Y → Z} {g : X → Y} (hf : ConeContraction f) (hg : ConeContraction g) :
    ConeContraction (f ∘ g) where
  dist_le _ _ := (hf.dist_le ..).trans (hg.dist_le ..)
  map_dilate _ _ := by simp only [Function.comp_apply, hg.map_dilate, hf.map_dilate]

end

lemma lipschitz {X Y : Type*} [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]
    {f : X → Y} (hf : ConeContraction f) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul (fun x y => by simpa using hf.dist_le x y)

end ConeContraction

variable {X Y : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
  [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : X → Y}

lemma dist_coneAdd_sq_le (x y p : X) :
    dist p (coneAdd x y) ^ 2 ≤ dist p x ^ 2 + dist y 0 ^ 2 +
      2 * (pairing x y - pairing p y) := by
  rw [dist_sq_eq, ← pairing_self (coneAdd ..), pairing_coneAdd_self,
    pairing_self, pairing_self, dist_sq_eq p x, pairing_comm p (coneAdd ..),
    pairing_comm p x, pairing_comm p y]
  linear_combination 2 * pairing_coneAdd_ge x y p

lemma dist_coneAdd_left (x y : X) : dist (coneAdd x y) x = dist y 0 := by
  simpa using dist_coneAdd_flow x y zero_le_one (le_refl 0)

lemma dist_coneAdd_right (x y : X) : dist (coneAdd x y) y = dist x 0 := by
  rw [coneAdd_comm, dist_coneAdd_left]

namespace ConeContraction

variable {x y u v : X}

lemma map_zero (hf : ConeContraction f) : f 0 = 0 := by simpa using hf.map_dilate 0 0

lemma radius_le (hf : ConeContraction f) (x : X) : dist (f x) 0 ≤ dist x 0 := by
  simpa only [hf.map_zero] using hf.dist_le x 0

lemma map_coneAdd_of_dist (hf : ConeContraction f) (he : dist (f x) (f y) = dist x y) :
    f (coneAdd x y) = coneAdd (f x) (f y) := by
  rw [coneAdd, hf.map_dilate, map_interp_of_dist_eq hf.dist_le he]
  rfl

lemma pairing_le (hf : ConeContraction f) (hy : dist (f y) 0 = dist y 0) (x : X) :
    pairing x y ≤ pairing (f x) (f y) := by
  apply CAT0.le_of_le_add_mul ((dist x 0 ^ 2 - dist (f x) 0 ^ 2) / 2)
  intro t ht _
  have hd := pow_le_pow_left₀ dist_nonneg (hf.dist_le (dilate t x) y) 2
  rw [hf.map_dilate, dist_sq_eq, dist_sq_eq (dilate t x), hy,
    dist_dilate_zero _ ht.le, dist_dilate_zero _ ht.le, pairing_dilate _ _ ht.le,
    pairing_dilate _ _ ht.le] at hd
  apply (mul_le_mul_iff_right₀ ht).mp
  linear_combination hd / 2

lemma map_coneAdd_error (hf : ConeContraction f) (hy : dist (f y) 0 = dist y 0) (x : X) :
    dist (f (coneAdd x y)) (coneAdd (f x) (f y)) ^ 2 ≤
      2 * (pairing (f x) (f y) - pairing x y) := by
  have hd := pow_le_pow_left₀ dist_nonneg (hf.dist_le (coneAdd x y) x) 2
  rw [dist_coneAdd_left] at hd
  have hp := hf.pairing_le hy (coneAdd x y)
  rw [pairing_coneAdd_right, pairing_self] at hp
  apply (dist_coneAdd_sq_le ..).trans
  rw [hy]
  linear_combination hd + 2 * hp

lemma map_coneAdd (hf : ConeContraction f) (hy : dist (f y) 0 = dist y 0)
    (hp : pairing (f x) (f y) = pairing x y) :
    f (coneAdd x y) = coneAdd (f x) (f y) := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  simpa only [hp, sub_self, mul_zero] using hf.map_coneAdd_error hy x

lemma map_opposite (hf : ConeContraction f) (h : ConeOpposite u v)
    (he : dist (f u) (f v) = dist u v) :
    ConeOpposite (f u) (f v) := by
  rw [ConeOpposite, ← hf.map_coneAdd_of_dist he, h.add_eq, hf.map_zero]

lemma radius_eq (hf : ConeContraction f) (h : ConeOpposite u v)
    (he : dist (f u) (f v) = dist u v) :
    dist (f u) 0 = dist u 0 := by
  rw [(hf.map_opposite h he).dist_eq, h.dist_eq] at he
  linear_combination he / 2

lemma pairing_eq (hf : ConeContraction f) (hx : ConeParallel u v x)
    (he : dist (f u) (f v) = dist u v) :
    pairing (f x) (f u) = pairing x u := by
  have h := hf.map_opposite hx.opp he
  have hu := hf.radius_eq hx.opp he
  have hv : dist (f v) 0 = dist v 0 := by rw [← h.radius_eq, hu, hx.opp.radius_eq]
  refine le_antisymm ?_ (hf.pairing_le hu x)
  linear_combination h.sum_le (f x) + hf.pairing_le hv x - hx.eq

lemma map_parallel (hf : ConeContraction f) (hx : ConeParallel u v x)
    (he : dist (f u) (f v) = dist u v) :
    ConeParallel (f u) (f v) (f x) := by
  refine ⟨hf.map_opposite hx.opp he, ?_⟩
  rw [hf.pairing_eq hx he, hf.pairing_eq hx.symm (by rw [dist_comm, he, dist_comm]), hx.eq]

lemma map_transverse (hf : ConeContraction f) (hx : ConeTransverse u v x)
    (he : dist (f u) (f v) = dist u v) :
    ConeTransverse (f u) (f v) (f x) :=
  (hf.map_parallel hx.parallel he).transverse (by rw [hf.pairing_eq hx.parallel he, hx.left])

lemma map_translate (hf : ConeContraction f) (hx : ConeParallel u v x)
    (he : dist (f u) (f v) = dist u v) :
    f (coneAdd x u) = coneAdd (f x) (f u) :=
  hf.map_coneAdd (hf.radius_eq hx.opp he) (hf.pairing_eq hx he)

omit [CAT0Cone X] [CAT0Cone Y] in
lemma map_line (hf : ConeContraction f) (u v : X) (a : ℝ) :
    f (coneLine u v a) = coneLine (f u) (f v) a := by
  unfold coneLine
  split <;> exact hf.map_dilate ..

lemma map_add_line (hf : ConeContraction f) (hx : ConeParallel u v x)
    (he : dist (f u) (f v) = dist u v) (a : ℝ) :
    f (coneAdd x (coneLine u v a)) = coneAdd (f x) (coneLine (f u) (f v) a) := by
  rw [← hf.map_line]
  apply hf.map_coneAdd
  · simp only [hf.map_line, ← coneLine_zero (f u) (f v), ← coneLine_zero u v]
    rw [(hf.map_opposite hx.opp he).dist_line_line, hx.opp.dist_line_line, hf.radius_eq hx.opp he]
  · rw [hf.map_line, (hf.map_parallel hx he).pairing_line, hx.pairing_line, hf.pairing_eq hx he]

end ConeContraction

lemma _root_.OAI.NumberTheory.Langlands.Isometry.coneContraction (hf : Isometry f) (h0 : f 0 = 0) :
    ConeContraction f where
  dist_le x y := (hf.dist_eq x y).le
  map_dilate a x := by
    rw [← dilate_clamp, ← dilate_clamp a (f x)]
    refine IsRadialPoint.eq ⟨?_, ?_⟩ (le_max_right ..)
    · rw [← h0, hf.dist_eq, hf.dist_eq, dist_dilate_zero _ (le_max_right ..)]
    · rw [← h0, hf.dist_eq, hf.dist_eq, dist_dilate_self _ (le_max_right ..)]

lemma _root_.OAI.NumberTheory.Langlands.Isometry.dilate (hf : Isometry f) (h0 : f 0 = 0) (a : ℝ) (x : X) :
    f (Langlands.dilate a x) = Langlands.dilate a (f x) :=
  (hf.coneContraction h0).map_dilate a x

lemma _root_.OAI.NumberTheory.Langlands.Isometry.coneAdd (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    f (Langlands.coneAdd x y) = Langlands.coneAdd (f x) (f y) :=
  (hf.coneContraction h0).map_coneAdd_of_dist (hf.dist_eq x y)

omit [CAT0Cone X] [CAT0Cone Y] in
lemma _root_.OAI.NumberTheory.Langlands.Isometry.pairing (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    Langlands.pairing (f x) (f y) = Langlands.pairing x y := by
  rw [Langlands.pairing, ← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq, Langlands.pairing]

end OAI.NumberTheory.Langlands
