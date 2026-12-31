module

public import OAI.NumberTheory.Langlands.CAT0Line
public import OAI.NumberTheory.Langlands.Tits
public import OAI.NumberTheory.Langlands.CAT0Basic
public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Module

/-!
# Affine families in CAT(0) spaces and their directions
-/

@[expose] public noncomputable section

open Filter Topology
namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands


variable {E X Y : Type*} [AddCommGroup E] [Module ℝ E] [MetricSpace X] [MetricSpace Y]

/-- Preserve parametrized segments. -/
def Affine (f : E → X) : Prop :=
  ∀ x y ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → f ((1-t) • x + t • y) = interp (f x) (f y) t

def pole (f : E → X) (v : E) : Tits X :=
  titsEnd (fun t ↦ f (t • v))

variable [CAT0 X] {f : E → X}

namespace Affine
variable (hf : Affine f)
include hf

theorem transfer [CAT0 Y] {g : E → Y}
    (hg : ∀ x y, dist (g x) (g y) = dist (f x) (f y)) :
    Affine g := by
  intro x y t ht ht'
  apply eq_interp ht ht'
  · rw [hg, hg, hf _ _ ht ht', dist_interp_left _ _ ht ht']
  · rw [hg, hg, hf _ _ ht ht', dist_interp_right _ _ ht ht']

private theorem unit (v : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (f (t • v)) (f 0) = t * dist (f v) (f 0) := by
  have h := hf 0 v ht ht'
  rw [smul_zero, zero_add] at h
  rw [h, dist_interp_left _ _ ht ht', dist_comm]

theorem pos (v : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (f (t • v)) (f 0) = t * dist (f v) (f 0) := by
  obtain h|h := le_total t 1
  · exact hf.unit v ht h
  · have hne : t ≠ 0 := ne_of_gt <| lt_of_lt_of_le zero_lt_one h
    have a := hf.unit (t • v) (inv_nonneg.mpr ht) (inv_le_one_of_one_le₀ h)
    rw [inv_smul_smul₀ hne] at a
    rw [a, mul_inv_cancel_left₀ hne]

theorem shift_le (x v : E) :
    dist (f (x+v)) (f x) ≤ dist (f v) (f 0) := by
  have h : 0 ≤ (1:ℝ)/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  let a := (2:ℝ) • x
  let b := (2:ℝ) • v
  have est := dist_interp_interp_le (f a) (f b) (f a) (f 0) h h'
  rw [← hf _ _ h h', ← hf _ _ h h', smul_zero, add_zero,
    show (1-(1:ℝ)/2) • a = x by unfold a; module,
    show (1/(2:ℝ)) • b = v by unfold b; module,
    dist_self, hf.pos v (by norm_num : 0 ≤ (2:ℝ))] at est
  linarith

omit [CAT0 X] in
theorem translate (x : E) : Affine (fun z ↦ f (x+z)) := by
  intro v w t h k
  rw [← hf _ _ h k]
  apply congrArg f
  module

theorem shift (x v : E) :
    dist (f (x+v)) (f x) = dist (f v) (f 0) := by
  apply le_antisymm (hf.shift_le ..)
  simpa using (hf.translate x).shift_le (-x) v

theorem diff (x y : E) :
    dist (f x) (f y) = dist (f (x-y)) (f 0) := by
  rw [← hf.shift y (x-y), add_sub_cancel]

theorem neg (x : E) :
    dist (f (-x)) (f 0) = dist (f x) (f 0) := by
  rw [dist_comm (f x), hf.diff 0 x, zero_sub]

theorem scale (x : E) (t : ℝ) :
    dist (f (t • x)) (f 0) = |t| * dist (f x) (f 0) := by
  obtain h|h := le_total 0 t
  · rw [abs_of_nonneg h, hf.pos _ h]
  · rw [← hf.neg (t • x), ← neg_smul, hf.pos _ (neg_nonneg.mpr h), abs_of_nonpos h]

theorem line0 (v : E) : IsGeoLine (fun t ↦ f (t • v)) := by
  apply IsGeoLine.of_dist (dist (f v) (f 0))
  intro s t
  rw [hf.diff, ← sub_smul, hf.scale]

theorem line (x v : E) : IsGeoLine (fun t ↦ f (x+t • v)) :=
  (hf.translate x).line0 v

variable [CompleteSpace X]

theorem pole_ray0 (v : E) {t : ℝ} (ht : 0 ≤ t) :
    (pole f v).ray (f 0) t = f (t • v) := by
  simpa [pole] using (hf.line0 v).ray.titsEnd_ray ht

theorem pole_ray (x v : E) {t : ℝ} (ht : 0 ≤ t) :
    (pole f v).ray (f x) t = f (x + t • v) := by
  have h := (hf.line x v).ray.asymptotic_bounded (pole f v) (f 0) (dist (f x) (f 0)) ?_ ht
  · simpa using h.symm
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hf.pole_ray0 v ht, add_comm, hf.shift]

theorem pole_zero : pole f 0 = 0 := by
  apply dist_eq_zero.mp
  simpa [pole] using (hf.line0 0).end_speed

theorem dist_pole (v w : E) :
    dist (pole f v) (pole f w) = dist (f v) (f w) := by
  refine tendsto_nhds_unique ((pole f v).tendsto_ratio (pole f w) (f 0) (f 0))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [hf.pole_ray0 v ht.le, hf.pole_ray0 w ht.le, hf.diff (t • v),
    ← smul_sub, hf.pos _ ht.le, ← hf.diff, mul_div_cancel_left₀ _ ht.ne']

end Affine

end OAI.Geometry.Langlands.Belt
