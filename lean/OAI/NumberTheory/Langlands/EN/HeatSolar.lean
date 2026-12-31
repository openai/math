module

public import OAI.NumberTheory.Langlands.EN.EntropyHeat
public import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Entropy in cones; solar transport

In cones, entropy and heat are simply pairing and cone addition
(with signs). A solar map reduces entropy and commutes with heating
under equality in the entropy comparison. Gain in loss on heating
(`Wv:gates:heating`).
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter

variable {K : LabelKit} {G H : Geo K} {A B : Lab K} {t : ℝ}

section Cone

variable [IsCone G] (p : Piece A B)

lemma entropy_eq_neg_pairing (x : State G A) :
    entropy p x = -pairing x (tag G p) := by
  rw [entropy, Tits.busemann_to_base, zero_pairing, readDir_one, zero_sub]

lemma heat_eq_coneAdd (x : State G A) (t : ℝ) :
    heat p x t = coneAdd x (dilate t (tag G p)) := by
  rw [heat, Tits.ray_to_base, readDir_one]

lemma heat_eq_coneAdd_readLine (x : State G A) (ht : 0 ≤ t) :
    heat p x t = coneAdd x (readLine G p t) := by
  rw [heat_eq_coneAdd, dilate_tag _ _ ht]

lemma entropy_dilate (x : State G A) (ht : 0 ≤ t) : entropy p (dilate t x) = t * entropy p x := by
  rw [entropy_eq_neg_pairing, pairing_dilate _ _ ht, entropy_eq_neg_pairing, mul_neg]

lemma dilate_heat (x : State G A) {c : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    dilate c (heat p x t) = heat p (dilate c x) (c*t) := by
  rw [heat_eq_coneAdd, heat_eq_coneAdd, dilate_coneAdd _ _ hc, dilate_dilate _ hc ht]

end Cone

section Transport

variable {K' : LabelKit} {G' : Geo K'} {A' B' : Lab K'}
variable (p : Piece A B) (q : Piece A' B') (f : State G A → State G' A') (c : ℝ)

lemma rate_of_dist_sq
    (hd : ∀ x y, dist (f x) (f y) ^ 2 = c * dist x y ^ 2)
    (hr : ∀ t, 0 ≤ t → f (readLine G p t) = readLine G' q t) :
    rate G' B' = c * rate G B := by
  rw [← dist_tag_zero_sq G' q, ← dist_tag_zero_sq G p, tag, ← hr _ zero_le_one]
  have h0 : f 0 = 0 := by simpa using hr 0 le_rfl
  rw [← h0, hd, tag]

lemma entropy_of_dist_sq
    (hd : ∀ x y, dist (f x) (f y) ^ 2 = c * dist x y ^ 2)
    (hr : ∀ t, 0 ≤ t → f (readLine G p t) = readLine G' q t)
    (x : State G A) : entropy q (f x) = c * entropy p x := by
  rw [← neg_inj, ← mul_neg]
  apply tendsto_nhds_unique (tendsto_neg_entropy ..)
  refine ((tendsto_neg_entropy p x).const_mul c).congr' ?_
  have h0 : f 0 = 0 := by simpa using hr 0 le_rfl
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← hr t ht, pairing_of_dist_sq f c h0 hd, mul_div_assoc]

variable (hf : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2)
  (hr : ∀ t, 0 ≤ t → f (readLine G p t) = readLine G' q t)
  (he : rate G' B' = c * rate G B)
include hf hr he

lemma entropy_of_dist_sq_le (x : State G A) : entropy q (f x) ≤ c * entropy p x := by
  have hx := tendsto_entropy p x 0
  have hy := tendsto_entropy q (f x) 0
  rw [entropy_zero, sub_zero] at hx hy
  refine le_of_tendsto_of_tendsto hy (hx.const_mul c) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [heat_at_zero _ _ ht.le, heat_at_zero _ _ ht.le, he, ← hr _ ht.le, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination hf x (readLine G p t)

lemma heat_of_dist_sq_le (x : State G A) (ht : 0 ≤ t) :
    dist (f (heat p x t)) (heat q (f x) t) ^ 2 ≤
      2*t*(c * entropy p x - entropy q (f x)) := by
  rw [dist_comm]
  apply (dist_heat_sq_le _ _ _ ht).trans
  have hb := entropy_of_dist_sq_le p q f c hf hr he (heat p x t)
  rw [entropy_heat p x ht] at hb
  have hd := hf x (heat p x t)
  rw [dist_comm x, dist_heat_self_sq _ _ ht] at hd
  rw [he]
  linear_combination hd + 2*t*hb

lemma heat_of_entropy_eq (x : State G A) (hx : entropy q (f x) = c * entropy p x) (t : ℝ) :
    f (heat p x t) = heat q (f x) t := by
  rcases le_total t 0 with ht|ht
  · rw [heat_nonpos _ _ ht, heat_nonpos _ _ ht]
  simpa [hx] using heat_of_dist_sq_le p q f c hf hr he x ht

omit hf he hr in
lemma heat_of_dist_sq
    (hd : ∀ x y, dist (f x) (f y) ^ 2 = c * dist x y ^ 2)
    (hr : ∀ t, 0 ≤ t → f (readLine G p t) = readLine G' q t)
    (x : State G A) (t : ℝ) :
    f (heat p x t) = heat q (f x) t :=
  heat_of_entropy_eq p q f c (fun x y => (hd x y).le) hr
    (rate_of_dist_sq p q f c hd hr) x (entropy_of_dist_sq p q f c hd hr _) t

end Transport

namespace Solar

variable (R : Solar G H)

lemma dist_sq_le (x y : State G A) :
    dist (R x) (R y) ^ 2 ≤ dist x y ^ 2 :=
  pow_le_pow_left₀ dist_nonneg (R.dist_le x y) _

variable (p : Piece A B)

lemma entropy_le (x : State G A) :
    entropy p (R x) ≤ entropy p x := by
  simpa using entropy_of_dist_sq_le p p R.app 1
    (fun a b => by rw [one_mul]; exact R.dist_sq_le a b)
    (fun t _ => R.map_readLine p t) (by rw [one_mul, R.rate_target]) x

lemma dist_heat_map_sq_le (x : State G A) (ht : 0 ≤ t) :
    dist (R (heat p x t)) (heat p (R x) t) ^ 2 ≤ 2*t*(entropy p x - entropy p (R x)) := by
  simpa using heat_of_dist_sq_le p p R.app 1
    (fun a b => by rw [one_mul]; exact R.dist_sq_le a b)
    (fun s _ => R.map_readLine p s) (by rw [one_mul, R.rate_target]) x ht

lemma map_heat_of_eq (x : State G A) (hx : entropy p (R x) = entropy p x) (t : ℝ) :
    R (heat p x t) = heat p (R x) t := by
  rcases le_total t 0 with ht|ht
  · rw [heat_nonpos _ _ ht, heat_nonpos _ _ ht]
  simpa [hx] using R.dist_heat_map_sq_le p x ht

lemma Isometric.entropy_eq {R : Solar G H} (h : R.Isometric) (x : State G A) :
    entropy p (R x) = entropy p x := by
  simpa using entropy_of_dist_sq p p R.app 1 (by intros; rw [one_mul, h.dist_map])
    (fun s _ => R.map_readLine p s) x

lemma Isometric.map_heat {R : Solar G H} (h : R.Isometric) (x : State G A) (t : ℝ) :
    R (heat p x t) = heat p (R x) t :=
  R.map_heat_of_eq p x (h.entropy_eq p x) t

variable [IsCone G]

lemma dir_tag : R.dir (tag G p) = readDir H p :=
  Tits.unique 0 fun _ ht => by rw [R.dir_ray, dilate_tag G p ht,
    R.map_readLine, readDir_ray H p ht]

lemma J_tag (y : State H A) : R.J (tag G p) y = -entropy p y := by
  rw [entropy, ← R.dir_tag]
  rfl

lemma J_readLine (y : State H A) (ht : 0 ≤ t) :
    R.J (readLine G p t) y = -(t * entropy p y) := by
  rw [← dilate_tag _ _ ht, J_dilate _ _ _ ht, J_tag, mul_neg]

lemma J_heat (x : State G A) (y : State H A) (ht : 0 ≤ t) :
    R.J x y + t * pairing x (tag G p) ≤ R.J x (heat p y t) := by
  rw [heat, ← R.dir_tag]
  exact R.J_dir_ray _ _ _ ht

end Solar
end OAI.NumberTheory.Langlands.EN
