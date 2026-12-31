module

public import OAI.NumberTheory.Langlands.CAT0Flat
public import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# CAT(0) cones: radial calculus

Similarity of radial contractions implies exact flatness along radial
segments (the comparison used to prove contraction has to be equality
at every step). Hence every triangle with vertex zero is flat.
Dilation scales pairings, and pairing is concave in each argument.
Compare Paper 7, Nonpositive curvature: we use the
quadratic language rather than comparison angles.
-/

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

open Langlands

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] [Zero X]

lemma pairing_comm (x y : X) : pairing x y = pairing y x := by
  rw [pairing, pairing, dist_comm y x, add_comm]

lemma dist_sq_eq (x y : X) :
    dist x y ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 - 2 * pairing x y := by
  rw [pairing]
  ring

@[simp] lemma pairing_zero (x : X) : pairing x 0 = 0 := by simp [pairing]
@[simp] lemma zero_pairing (x : X) : pairing 0 x = 0 := by rw [pairing_comm, pairing_zero]

@[simp] lemma pairing_self (x : X) : pairing x x = dist x 0 ^ 2 := by
  rw [pairing, dist_self]
  ring

lemma pairing_eq_of_dist_zero {x y : X} (h : dist x y = 0) (z : X) :
    pairing x z = pairing y z := by
  rw [pairing, pairing, dist_eq_of_dist_zero_left h, dist_eq_of_dist_zero_left h]

section Lipschitz
variable [CAT0 X]

lemma pairing_quadrilateral (x y z w : X) :
    |pairing x z - pairing x w - pairing y z + pairing y w| ≤ dist x y * dist z w := by
  unfold pairing
  rw [abs_le]
  constructor
  · linear_combination (abs_le.mp (CAT0.abs_quadrilateral x y z w)).1 / 2
  · linear_combination (abs_le.mp (CAT0.abs_quadrilateral x y z w)).2 / 2

lemma abs_pairing_sub_le (x y z : X) :
    |pairing x z - pairing y z| ≤ dist x y * dist z 0 := by
  simpa using pairing_quadrilateral x y z 0

lemma abs_pairing_le (x y : X) : |pairing x y| ≤ dist x 0 * dist y 0 := by
  simpa using abs_pairing_sub_le x 0 y

end Lipschitz

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.pairing {ι : Type*} {f g : ι → X} {x y : X} {l : Filter ι}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => Langlands.pairing (f i) (g i)) l (𝓝 (Langlands.pairing x y)) := by
  have hz := tendsto_const_nhds (x := (0 : X)) (f := l)
  exact ((((hf.dist hz).pow 2).add ((hg.dist hz).pow 2)).sub ((hf.dist hg).pow 2)).div_const 2

@[fun_prop]
lemma _root_.OAI.NumberTheory.Langlands.Continuous.pairing {ι : Type*} [TopologicalSpace ι] {f g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => Langlands.pairing (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).pairing (hg.tendsto i)

lemma dilate_clamp (r : ℝ) (x : X) : dilate (max r 0) x = dilate r x := by
  simp only [dilate, max_eq_left (le_max_right _ _)]

variable [CAT0Cone X]

lemma flatTriangle_zero_left (x y : X) : FlatTriangle 0 x y := by
  intro t ht ht'
  rcases ht.eq_or_lt with rfl | ht''
  · have he := dist_interp_left 0 x ht ht'
    rw [zero_mul] at he
    rw [dist_eq_of_dist_zero_left he]
    ring
  refine le_antisymm (dist_interp_sq_le _ _ _ ht ht') ?_
  have h := dist_interp_sq_le 0 y (interp 0 x t) ht ht'
  rw [CAT0Cone.similar y x t ht ht', dist_comm 0 (interp ..),
    dist_interp_left 0 x ht ht', dist_comm y (interp ..), dist_comm y x] at h
  apply (mul_le_mul_iff_right₀ ht'').mp
  linear_combination h

lemma flatTriangle_zero (x y : X) : FlatTriangle x y 0 :=
  (flatTriangle_zero_left x y).swap_left.swap_right

lemma pairing_interp_ge (x y z : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * pairing x z + t * pairing y z ≤ pairing (interp x y t) z := by
  unfold pairing
  rw [flatTriangle_zero x y t ht ht']
  linear_combination dist_interp_sq_le x y z ht ht' / 2

lemma pairing_interp_eq (x y z : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hflat : FlatTriangle x y z) :
    pairing (interp x y t) z = (1 - t) * pairing x z + t * pairing y z := by
  unfold pairing
  rw [flatTriangle_zero x y t ht ht', hflat t ht ht']
  ring

lemma pairing_interp_zero (x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairing (interp 0 x t) y = t * pairing x y := by
  rw [pairing_interp_eq _ _ _ ht ht' (flatTriangle_zero_left x y), zero_pairing, mul_zero,
    zero_add]

variable {x p : X} {r s : ℝ}

lemma IsRadialPoint.pairing_eq (h : IsRadialPoint x r p) (hr : 0 ≤ r) (y : X) :
    pairing p y = r * pairing x y := by
  rcases le_total r 1 with hr' | hr'
  · have h0 : dist p (interp 0 x r) = 0 := by
      apply dist_interp_eq_zero hr hr'
      · rw [h.1, dist_comm]
      · rw [h.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr'), dist_comm]
    rw [pairing_eq_of_dist_zero h0, pairing_interp_zero x y hr hr']
  · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr'
    have hs := inv_nonneg.mpr hr
    have hs' := inv_le_one_of_one_le₀ hr'
    have h0 : dist x (interp 0 p r⁻¹) = 0 := by
      apply dist_interp_eq_zero hs hs'
      · rw [dist_comm 0 p, h.1, inv_mul_cancel_left₀ hr0.ne']
      · rw [dist_comm 0 p, h.1, sub_mul, inv_mul_cancel_left₀ hr0.ne',
          dist_comm x p, h.2, abs_of_nonneg (sub_nonneg.mpr hr'), sub_mul, one_mul, one_mul]
    rw [pairing_eq_of_dist_zero h0, pairing_interp_zero p y hs hs',
      mul_inv_cancel_left₀ hr0.ne']

lemma isRadialPoint_dilate (x : X) (hr : 0 ≤ r) : IsRadialPoint x r (dilate r x) := by
  simp only [dilate, max_eq_left hr]
  exact Classical.epsilon_spec (CAT0Cone.radial x r hr)

lemma pairing_dilate (x y : X) (hr : 0 ≤ r) : pairing (dilate r x) y = r * pairing x y :=
  (isRadialPoint_dilate _ hr).pairing_eq hr y

lemma pairing_dilate_right (x y : X) (hr : 0 ≤ r) :
    pairing x (dilate r y) = r * pairing x y := by
  rw [pairing_comm, pairing_dilate _ _ hr, pairing_comm]

lemma dist_dilate_zero (x : X) (hr : 0 ≤ r) : dist (dilate r x) 0 = r * dist x 0 :=
  (isRadialPoint_dilate _ hr).1

lemma dist_dilate_self (x : X) (hr : 0 ≤ r) : dist (dilate r x) x = |r - 1| * dist x 0 :=
  (isRadialPoint_dilate _ hr).2

lemma dist_dilate_sq (x y : X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (dilate r x) (dilate s y) ^ 2 =
      r ^ 2 * dist x 0 ^ 2 + s ^ 2 * dist y 0 ^ 2 - 2 * r * s * pairing x y := by
  rw [dist_sq_eq, dist_dilate_zero _ hr, dist_dilate_zero _ hs,
    pairing_dilate _ _ hr, pairing_dilate_right _ _ hs]
  ring

lemma dist_dilate (x y : X) (hr : 0 ≤ r) : dist (dilate r x) (dilate r y) = r * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg)).mp
  rw [dist_dilate_sq _ _ hr hr, mul_pow, dist_sq_eq x y]
  ring

lemma dist_dilate_dilate (x : X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (dilate r x) (dilate s x) = |r - s| * dist x 0 := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [dist_dilate_sq _ _ hr hs, mul_pow, sq_abs, pairing_self]
  ring

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.dilate {ι : Type*} {f : ι → ℝ} {g : ι → X} {l : Filter ι}
    (hf : Tendsto f l (𝓝 r)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => Langlands.dilate (f i) (g i)) l (𝓝 (Langlands.dilate r x)) := by
  have h := hf.max (tendsto_const_nhds (x := 0))
  have hlim : Tendsto (fun i => max (f i) 0 * dist (g i) x + |max (f i) 0 - max r 0| * dist x 0) l
      (𝓝 0) := by
    simpa using (h.mul (hg.dist (tendsto_const_nhds (x := x)))).add
      ((h.sub_const (max r 0)).abs.mul_const (dist x 0))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dilate_clamp (f i), ← dilate_clamp r]
  exact (dist_triangle _ (Langlands.dilate (max (f i) 0) x) _).trans (by
    rw [dist_dilate _ _ (le_max_right ..),
      dist_dilate_dilate _ (le_max_right ..) (le_max_right ..)])

@[fun_prop]
lemma _root_.OAI.NumberTheory.Langlands.Continuous.dilate {ι : Type*} [TopologicalSpace ι] {f : ι → ℝ} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => Langlands.dilate (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).dilate (hg.tendsto i)

end Pseudo

variable {X : Type*} [MetricSpace X] [Zero X] {x y : X} {r s : ℝ}

lemma eq_of_pairing_eq (h : ∀ z, pairing x z = pairing y z) : x = y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_eq, ← pairing_self, ← pairing_self,
    h x, ← h y, pairing_comm y x]
  ring

variable [CAT0Cone X]

lemma IsRadialPoint.eq (h : IsRadialPoint x r y) (hr : 0 ≤ r) : y = dilate r x :=
  eq_of_pairing_eq fun z => by rw [pairing_dilate _ _ hr, h.pairing_eq hr]

@[simp] lemma one_dilate (x : X) : dilate 1 x = x := by
  rw [← dist_eq_zero, dist_dilate_self _ zero_le_one, sub_self, abs_zero, zero_mul]

@[simp] lemma zero_dilate (x : X) : dilate 0 x = 0 := by
  rw [← dist_eq_zero, dist_dilate_zero _ le_rfl, zero_mul]

@[simp] lemma dilate_zero (r : ℝ) : dilate r (0 : X) = 0 := by
  rw [← dist_eq_zero, ← dilate_clamp, dist_dilate_zero _ (le_max_right ..), dist_self, mul_zero]

lemma interp_zero_left (x : X) (hr : 0 ≤ r) (hr' : r ≤ 1) : interp 0 x r = dilate r x :=
  eq_of_pairing_eq fun z => by rw [pairing_interp_zero _ _ hr hr', pairing_dilate _ _ hr]

lemma dilate_dilate (x : X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dilate r (dilate s x) = dilate (r * s) x :=
  eq_of_pairing_eq fun z => by
    rw [pairing_dilate _ _ hr, pairing_dilate _ _ hs, pairing_dilate _ _ (mul_nonneg hr hs),
      mul_assoc]

lemma dilate_interp (x y : X) (r t : ℝ) :
    dilate r (interp x y t) = interp (dilate r x) (dilate r y) t := by
  suffices h : ∀ r t, 0 ≤ r → 0 ≤ t → t ≤ 1 →
      dilate r (interp x y t) = interp (dilate r x) (dilate r y) t by
    simpa only [dilate_clamp, interp_clamp] using
      h (max r 0) (max 0 (min t 1)) (le_max_right ..) (le_max_left ..)
        (max_le zero_le_one (min_le_right ..))
  intro r t hr ht ht'
  apply eq_interp ht ht'
  · rw [dist_dilate _ _ hr, dist_dilate _ _ hr, dist_interp_left _ _ ht ht', mul_left_comm]
  · rw [dist_dilate _ _ hr, dist_dilate _ _ hr, dist_interp_right _ _ ht ht', mul_left_comm]

end OAI.NumberTheory.Langlands
