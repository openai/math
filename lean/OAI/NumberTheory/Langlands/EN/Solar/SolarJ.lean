module

public import OAI.NumberTheory.Langlands.SunJ
public import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp

/-!
# The solar pairing on registers

Additivity on split products and translation identities
(`Wv:gates:solar`). Wrappers for the general SunMap API.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Solar

open Lab _root_.Filter Topology

variable {K : LabelKit} {G H : Geo K} {A B : Lab K} [IsCone G] (R : Solar G H)

lemma dir_ray (x : State G A) (t : ℝ) :
    (R.dir x).ray 0 t = R (dilate t x) :=
  (R.atLab A).dir_ray x t

lemma dir_one (x : State G A) : (R.dir x).ray 0 1 = R x := (R.atLab A).dir_one x

@[simp] lemma dir_speed (x : State G A) : dist (R.dir x) 0 = dist x 0 :=
  (R.atLab A).dir_speed x

lemma dist_dir_le (x y : State G A) : dist (R.dir x) (R.dir y) ≤ dist x y :=
  (R.atLab A).dist_dir_le x y

lemma pairing_le_dir (x y : State G A) : pairing x y ≤ pairing (R.dir x) (R.dir y) :=
  (R.atLab A).pairing_le_dir x y

lemma dir_dilate (x : State G A) (c : ℝ) : R.dir (dilate c x) = dilate c (R.dir x) :=
  (R.atLab A).dir_dilate x c

lemma tendsto_J (x : State G A) (y : State H A) :
    Tendsto (fun t => pairing (R (dilate t x)) y / t) atTop (𝓝 (R.J x y)) :=
  (R.atLab A).tendsto_J x y

lemma J_le_pairing (x : State G A) (y : State H A) : R.J x y ≤ pairing (R x) y :=
  (R.atLab A).J_le_pairing x y

omit [IsCone G] in
@[simp] lemma J_zero_right (x : State G A) : R.J x 0 = 0 :=
  (R.atLab A).J_zero_right x

@[simp] lemma J_zero_left (y : State H A) : R.J 0 y = 0 :=
  (R.atLab A).J_zero_left y

lemma J_cross (x x' : State G A) (y y' : State H A) :
    |R.J x y - R.J x y' - (R.J x' y - R.J x' y')| ≤ dist x x' * dist y y' :=
  (R.atLab A).J_cross x x' y y'

lemma abs_J_sub_left (x x' : State G A) (y : State H A) :
    |R.J x y - R.J x' y| ≤ dist x x' * dist y 0 :=
  (R.atLab A).abs_J_sub_left x x' y

lemma abs_J_sub_right (x : State G A) (y y' : State H A) :
    |R.J x y - R.J x y'| ≤ dist x 0 * dist y y' :=
  (R.atLab A).abs_J_sub_right x y y'

lemma abs_J (x : State G A) (y : State H A) : |R.J x y| ≤ dist x 0 * dist y 0 :=
  (R.atLab A).abs_J x y

@[fun_prop] lemma continuous_J {T : Type*} [TopologicalSpace T] {x : T → State G A}
    {y : T → State H A}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => R.J (x t) (y t) :=
  (R.atLab A).continuous_J hx hy

lemma J_dilate (x : State G A) (y : State H A) {c : ℝ} (hc : 0 ≤ c) :
    R.J (dilate c x) y = c * R.J x y :=
  (R.atLab A).J_dilate x y hc

omit [IsCone G] in
lemma J_interp_right (x : State G A) (y y' : State H A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * R.J x y + t * R.J x y' ≤ R.J x (interp y y' t) :=
  (R.atLab A).J_interp_right x y y' ht ht'

omit [IsCone G] in
lemma J_ray (x : State G A) (y : State H A) (ξ : Tits (State H A)) {t : ℝ} (ht : 0 ≤ t) :
    R.J x y + t * pairing (R.dir x) ξ ≤ R.J x (ξ.ray y t) :=
  (R.atLab A).J_ray x y ξ ht

lemma J_dir_ray (x x' : State G A) (y : State H A) {t : ℝ} (ht : 0 ≤ t) :
    R.J x y + t * pairing x x' ≤ R.J x ((R.dir x').ray y t) :=
  (R.atLab A).J_dir_ray x x' y ht

lemma pairing_le_J_map (x x' : State G A) : pairing x x' ≤ R.J x (R x') :=
  (R.atLab A).pairing_le_J_map x x'

@[simp] lemma J_map_self (x : State G A) : R.J x (R x) = dist x 0 ^ 2 :=
  (R.atLab A).J_map_self x

lemma J_comp_ge {I : Geo K} (S : Solar H I) (x : State G A) (y : State H A) :
    R.J x y ≤ (S.comp R).J x (S y) :=
  (R.atLab A).J_comp_ge (S.atLab A) x y

lemma J_eq_pairing [IsCone H] (x : State G A) (y : State H A) :
    R.J x y = pairing (R x) y :=
  (R.atLab A).J_eq_pairing x y

@[simp] lemma J_id (x y : State G A) : (id G).J x y = pairing x y :=
  (id G).J_eq_pairing x y

lemma J_of_dist_sq {K' : LabelKit} {G' H' : Geo K'} [IsCone G'] (R' : Solar G' H') {A' : Lab K'}
    (f : State G A → State G' A') (g : State H A → State H' A') (c : ℝ)
    (hf0 : f 0 = 0) (hf : ∀ a b, dist (f a) (f b) ^ 2 = c * dist a b ^ 2)
    (hg : ∀ a b, dist (g a) (g b) ^ 2 = c * dist a b ^ 2)
    (he : ∀ x, R' (f x) = g (R x)) (x : State G A) (y : State H A) :
    R'.J (f x) (g y) = c * R.J x y :=
  (R.atLab A).J_of_dist_sq (R'.atLab A') f g c hf0 hf hg he x y

lemma J_push (e : Gate A B) (x : State G A) (y : State H A) :
    R.J (push e x) (push e y) = R.J x y := by
  apply tendsto_nhds_unique (R.tendsto_J ..)
  exact (R.tendsto_J x y).congr fun _ => by rw [← push_dilate, R.map_push, pairing_push]

lemma J_tens (x : State G A) (y : State G B) (u : State H A) (v : State H B) :
    R.J (x ⊗ₑ y) (u ⊗ₑ v) = R.J x u + R.J y v := by
  apply tendsto_nhds_unique (R.tendsto_J ..)
  exact ((R.tendsto_J x u).add (R.tendsto_J y v)).congr fun _ => by
    rw [dilate_tens, R.map_tens, pairing_tens, add_div]

lemma J_warm_left (x : State G A) (y : State H A) (t : ℝ) :
    R.J (warm x t) y = R.J x y + t * lon y := by
  apply tendsto_nhds_unique (R.tendsto_J ..)
  refine ((R.tendsto_J x y).add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [dilate_warm _ _ hs.le, R.map_warm, pairing_warm]
  field_simp

lemma J_warm_right (x : State G A) (y : State H A) (t : ℝ) :
    R.J x (warm y t) = R.J x y + t * lon x := by
  apply tendsto_nhds_unique (R.tendsto_J ..)
  refine ((R.tendsto_J x y).add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [pairing_comm _ (warm ..), pairing_warm, R.lon_map, lon_dilate _ hs.le, pairing_comm y]
  field_simp

lemma J_anchor_left (y : State H A) (t : ℝ) :
    R.J (anchor G A t) y = t * lon y := by rw [anchor, J_warm_left, J_zero_left, zero_add]

lemma J_anchor_right (x : State G A) (t : ℝ) :
    R.J x (anchor H A t) = t * lon x := by rw [anchor, J_warm_right, J_zero_right, zero_add]

end OAI.NumberTheory.Langlands.EN.Solar
