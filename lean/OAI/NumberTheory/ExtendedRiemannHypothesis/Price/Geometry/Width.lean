module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width

/-! # Width of cells

Express the Gaussian width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

/-- Angular formula with angular measure normalized as half arc length. -/
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]

/-- Gaussian width is independent of finite generating set. -/
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

lemma width_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s).width = Flat.width s := by
  rw [width_hull, Finset.insert_eq_of_mem hs]

lemma integrable_support : Integrable K.support angular :=
  K.support.continuous.integrable_angular

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

lemma width_mono : Monotone width := by
  intro K L h
  simp only [width_eq_angular]
  exact integral_mono K.integrable_support L.integrable_support (support_mono h)

lemma width_nonneg : 0 ≤ K.width := width_zero ▸ width_mono K.zero_le

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support

lemma width_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).width = a * K.width := by
  simp only [width_eq_angular, support_smul _ ha, PL.smul_apply, integral_const_mul]

lemma width_sup_le : (K ⊔ L).width ≤ K.width + L.width := by
  rw [← width_add]
  exact width_mono (sup_le (le_add_of_nonneg_right L.zero_le) (le_add_of_nonneg_left K.zero_le))

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x

lemma radius_le_width : K.radius ≤ K.width :=
  K.radius_le.mpr fun x hx => by
    rw [← width_seg]
    exact width_mono (seg_le.mpr hx)

lemma width_le : K.width ≤ π * K.radius := by
  rw [width_eq_angular]
  calc
    _ ≤ ∫ _P : Plane, K.radius ∂angular := by
      refine integral_mono_ae K.integrable_support (integrable_const _) ?_
      filter_upwards [ae_norm_angular] with P hP
      simpa [hP] using K.support_le_radius P
    _ = _ := by simp [angular_real_univ]

lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]

/-- Width increment on adjoining a point; this integral appears in the low cost
`B_low` of equation (r:normalized). -/
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
