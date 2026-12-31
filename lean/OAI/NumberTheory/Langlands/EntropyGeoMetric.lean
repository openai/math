module

public import OAI.NumberTheory.Langlands.EN.GeoBasic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Tactic.LinearCombination

/-!
# Metric facts for entropy geometries

Continuity; compatibility of tensor, push, temperature and longitude
with interpolation and cone operations. Paper 7, `Wv:gates:metric`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Langlands

open Langlands.Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

section Estimates

lemma isometry_push (e : Gate A B) : Isometry (push (G := G) e) :=
  Isometry.of_dist_eq (dist_push e)

lemma isometry_tens (x : State G A) (B : Lab K) : Isometry (fun y : State G B => x ⊗ₑ y) :=
  Isometry.of_dist_eq (dist_tens_tens_left x)

lemma isometry_warm (G : Geo K) (A : Lab K) (t : ℝ) :
    Isometry (fun x : State G A => warm x t) :=
  Isometry.of_dist_eq fun x y => dist_warm x y t

lemma dist_tens_le (x : State G A) (y : State G B) (u : State G A) (v : State G B) :
    dist (x ⊗ₑ y) (u ⊗ₑ v) ≤ dist x u + dist y v :=
  (dist_triangle _ (u ⊗ₑ y) _).trans_eq (by rw [dist_tens_tens_right, dist_tens_tens_left])

lemma dist_warm_warm_self (x : State G A) (s t : ℝ) :
    dist (warm x s) (warm x t) = |s - t| * √(rate G A) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_warm_warm, dist_warm_self_sq, mul_pow, sq_abs, Real.sq_sqrt (rate_nonneg ..)]

lemma dist_warm_le (x y : State G A) (s t : ℝ) :
    dist (warm x s) (warm y t) ≤ dist x y + |s - t| * √(rate G A) :=
  (dist_triangle _ (warm y s) _).trans_eq (by rw [dist_warm, dist_warm_warm_self])

lemma dist_anchor (G : Geo K) (A : Lab K) (s t : ℝ) :
    dist (anchor G A s) (anchor G A t) = |s - t| * √(rate G A) :=
  dist_warm_warm_self 0 s t

lemma dist_anchor_zero (G : Geo K) (A : Lab K) (t : ℝ) :
    dist (anchor G A t) 0 = |t| * √(rate G A) := by
  simpa only [anchor_zero, sub_zero] using dist_anchor G A t 0

lemma dist_anchor_one (G : Geo K) (A : Lab K) :
    dist (anchor G A 1) 0 = √(rate G A) := by rw [dist_anchor_zero, abs_one, one_mul]

lemma abs_lon_sub_le (x y : State G A) : |lon x - lon y| ≤ dist x y * √(rate G A) := by
  rw [lon_eq x, lon_eq y, ← dist_anchor_one]
  exact abs_pairing_sub_le ..

lemma abs_lon_le (x : State G A) : |lon x| ≤ dist x 0 * √(rate G A) := by
  simpa only [lon_zero, sub_zero] using abs_lon_sub_le x 0

end Estimates

section Continuity

variable {ι : Type*} {l : Filter ι} {x : ι → State G A} {a : State G A}
  {y : ι → State G B} {b : State G B} {s : ι → ℝ} {t : ℝ}

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.pushState (hx : Tendsto x l (𝓝 a)) (e : Gate A B) :
    Tendsto (fun i => push e (x i)) l (𝓝 (push e a)) :=
  ((isometry_push e).continuous.tendsto a).comp hx

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.tens (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => x i ⊗ₑ y i) l (𝓝 (a ⊗ₑ b)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_tens_le ..) ?_
  simpa only [add_zero] using hx.add hy

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.warm (hx : Tendsto x l (𝓝 a)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => warm (x i) (s i)) l (𝓝 (warm a t)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hs ⊢
  simp only [Real.dist_eq] at hs
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_warm_le ..) ?_
  simpa only [zero_mul, add_zero] using hx.add (hs.mul_const (√(rate G A)))

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.anchor (hs : Tendsto s l (𝓝 t)) (G : Geo K) (A : Lab K) :
    Tendsto (fun i => anchor G A (s i)) l (𝓝 (anchor G A t)) :=
  tendsto_const_nhds.warm hs

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.lon (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => lon (x i)) l (𝓝 (lon a)) := by
  simp only [lon_eq]
  exact hx.pairing tendsto_const_nhds

variable [TopologicalSpace ι]

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.pushState (hx : Continuous x) (e : Gate A B) :
    Continuous (fun i => push e (x i)) :=
  (isometry_push e).continuous.comp hx

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.tens (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => x i ⊗ₑ y i) :=
  continuous_iff_continuousAt.mpr fun i => (hx.tendsto i).tens (hy.tendsto i)

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.warm (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun i => warm (x i) (s i)) :=
  continuous_iff_continuousAt.mpr fun i => (hx.tendsto i).warm (hs.tendsto i)

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.anchor (hs : Continuous s) (G : Geo K) (A : Lab K) :
    Continuous (fun i => anchor G A (s i)) :=
  continuous_const.warm hs

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.lon (hx : Continuous x) :
    Continuous (fun i => lon (x i)) :=
  continuous_iff_continuousAt.mpr fun i => (hx.tendsto i).lon

end Continuity

section Interpolation

lemma push_interp (e : Gate A B) (x y : State G A) (t : ℝ) :
    push e (interp x y t) = interp (push e x) (push e y) t :=
  (isometry_push e).interp ..

lemma warm_interp (x y : State G A) (t a : ℝ) :
    warm (interp x y t) a = interp (warm x a) (warm y a) t :=
  (isometry_warm G A a).interp ..

lemma dist_tens_of_mul {x₁ x₂ u₁ u₂ : State G A} {y₁ y₂ v₁ v₂ : State G B} {t : ℝ} (ht : 0 ≤ t)
    (hx : dist x₁ x₂ = t * dist u₁ u₂) (hy : dist y₁ y₂ = t * dist v₁ v₂) :
    dist (x₁ ⊗ₑ y₁) (x₂ ⊗ₑ y₂) = t * dist (u₁ ⊗ₑ v₁) (u₂ ⊗ₑ v₂) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
  rw [dist_tens_sq, mul_pow, dist_tens_sq, hx, hy, mul_pow, mul_pow, mul_add]

lemma interp_tens (x : State G A) (y : State G B) (u : State G A) (v : State G B) (t : ℝ) :
    interp (x ⊗ₑ y) (u ⊗ₑ v) t = interp x u t ⊗ₑ interp y v t := by
  rw [← interp_clamp, ← interp_clamp x, ← interp_clamp y]
  have ht := le_max_left 0 (min t 1)
  have ht' := max_le zero_le_one (min_le_right t 1)
  symm
  refine eq_interp ht ht' ?_ ?_
  · exact (dist_tens_of_mul ht (dist_interp_left _ _ ht ht') (dist_interp_left _ _ ht ht')).le
  · exact (dist_tens_of_mul (sub_nonneg.mpr ht') (dist_interp_right _ _ ht ht')
      (dist_interp_right _ _ ht ht')).le

/-- Comparing all coefficients of linear functions. -/
lemma eq_of_all_mul_le {a b : ℝ} (c : ℝ) (h : ∀ t, t * (a - b) ≤ c) : a = b := by
  by_contra hn
  have ht := h ((c+1)/(a-b))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at ht
  exact (lt_add_one _).not_ge ht

lemma lon_interp (x y : State G A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    lon (interp x y t) = (1-t) * lon x + t * lon y := by
  apply eq_of_all_mul_le ((1-t)*dist x 0^2 + t*dist y 0^2 - t*(1-t)*dist x y^2 -
    dist (interp x y t) 0^2)
  intro s
  have h := dist_interp_sq_le x y (anchor G A (-s/2)) ht ht'
  rw [dist_anchor_sq, dist_anchor_sq, dist_anchor_sq] at h
  linear_combination h

lemma interp_warm (x y : State G A) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (warm x a) (warm y b) t = warm (interp x y t) ((1-t)*a + t*b) := by
  symm
  refine IsComparisonPoint.eq (fun z => ?_) ht ht'
  rw [dist_warm_warm, dist_warm_sq, lon_interp _ _ ht ht', dist_warm_sq, dist_warm_sq, dist_warm_sq]
  linear_combination dist_interp_sq_le x y z ht ht'

lemma interp_anchor (G : Geo K) (A : Lab K) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (anchor G A a) (anchor G A b) t = anchor G A ((1-t)*a + t*b) := by
  unfold anchor
  rw [interp_warm _ _ _ _ ht ht', interp_self]

end Interpolation

section Cone

variable [IsCone G] {r : ℝ}

lemma lon_dilate (x : State G A) (hr : 0 ≤ r) : lon (dilate r x) = r * lon x := by
  rw [lon_eq, pairing_dilate _ _ hr, ← lon_eq]

lemma dilate_warm (x : State G A) (t : ℝ) (hr : 0 ≤ r) :
    dilate r (warm x t) = warm (dilate r x) (r*t) := by
  refine eq_of_pairing_eq fun z => ?_
  rw [pairing_dilate _ _ hr, pairing_warm, pairing_warm, pairing_dilate _ _ hr,
    mul_add, mul_assoc]

lemma dilate_anchor (G : Geo K) [IsCone G] (A : Lab K) (t : ℝ) (hr : 0 ≤ r) :
    dilate r (anchor G A t) = anchor G A (r*t) := by
  unfold anchor
  rw [dilate_warm _ _ hr, dilate_zero]

lemma push_dilate (e : Gate A B) (r : ℝ) (x : State G A) :
    push e (dilate r x) = dilate r (push e x) := by
  refine eq_of_pairing_eq fun z => ?_
  obtain ⟨y,rfl⟩ := push_surjective e z
  have hr := le_max_right r 0
  rw [pairing_push, ← dilate_clamp, ← dilate_clamp _ (push e x),
    pairing_dilate _ _ hr, pairing_dilate _ _ hr, pairing_push]

lemma dilate_tens (r : ℝ) (x : State G A) (y : State G B) :
    dilate r (x ⊗ₑ y) = dilate r x ⊗ₑ dilate r y := by
  rw [← dilate_clamp, ← dilate_clamp _ x, ← dilate_clamp _ y]
  have hr := le_max_right r 0
  symm
  refine IsRadialPoint.eq ⟨?_, ?_⟩ hr
  · rw [← zero_tens_zero]
    exact dist_tens_of_mul hr (dist_dilate_zero x hr) (dist_dilate_zero y hr)
  · rw [← zero_tens_zero]
    exact dist_tens_of_mul (abs_nonneg _) (dist_dilate_self x hr) (dist_dilate_self y hr)

lemma lon_coneAdd (x y : State G A) : lon (coneAdd x y) = lon x + lon y := by
  rw [coneAdd, lon_dilate _ (by norm_num), lon_interp _ _ (by norm_num) (by norm_num)]
  ring

lemma coneAdd_warm (x y : State G A) (s t : ℝ) :
    coneAdd (warm x s) (warm y t) = warm (coneAdd x y) (s+t) := by
  unfold coneAdd
  rw [interp_warm _ _ _ _ (by norm_num) (by norm_num), dilate_warm _ _ (by norm_num)]
  congr 1
  ring

lemma push_coneAdd (e : Gate A B) (x y : State G A) :
    push e (coneAdd x y) = coneAdd (push e x) (push e y) := by
  unfold coneAdd
  rw [push_dilate, push_interp]

lemma coneAdd_tens (x : State G A) (y : State G B) (u : State G A) (v : State G B) :
    coneAdd (x ⊗ₑ y) (u ⊗ₑ v) = coneAdd x u ⊗ₑ coneAdd y v := by
  unfold coneAdd
  rw [interp_tens, dilate_tens]

lemma coneAdd_anchor (x : State G A) (t : ℝ) :
    coneAdd x (anchor G A t) = warm x t := by
  simpa only [anchor, warm_zero, coneAdd_zero, zero_add] using coneAdd_warm x 0 0 t

end Cone

end OAI.NumberTheory.Langlands.EN
