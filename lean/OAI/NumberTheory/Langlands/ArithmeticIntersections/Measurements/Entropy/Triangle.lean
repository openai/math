module

public import OAI.NumberTheory.Langlands.Direction
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
import OAI.NumberTheory.Langlands.Tensor.WidthBasic

/-!
# Widths of side-copy triples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Real (sqrt exp log)

open scoped Topology
open Tensor (meanWidth)
open scoped Classical

/-- Extending the shifted endpoint on a side-copy edge by a positive axial displacement.

Width cost when `w+d axis` and `w+T vec` already held.
Triangle perimeter:
Δ = (d + ‖T vec‖ − ‖T vec−d axis‖)/2 ≤ d * (1 + cos)/2.
-/
lemma Edge.advance (e : Edge) (s : Pole) (w : Plane) {T d : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d) :
    let a := w + d • s.axis
    let b := w + T • e.vec s
    let c := a + T • e.vec s
    meanWidth {a,b,c} - meanWidth {a,b} ≤ d * e.mass := by
  intro a b c
  have db : dist b c = d := by
    rw [dist_comm, dist_eq_norm, show c - b = d • s.axis by unfold c b a; abel,
      norm_smul, Pole.norm_axis, mul_one, Real.norm_of_nonneg hd]
  have da : dist c a = T * ‖e.vec s‖ := by
    rw [dist_eq_norm, show c - a = T • e.vec s by unfold c; abel,
      norm_smul, Real.norm_of_nonneg hT]

  rw [Tensor.meanWidth_triple, Tensor.meanWidth_pair, db, da, dist_comm a, dist_eq_norm,
    show b - a = T • e.vec s - d • s.axis by unfold a b; abel]
  have CS : ⟪e.vec s, T • e.vec s - d • s.axis⟫ ≤
      ‖e.vec s‖ * ‖T • e.vec s - d • s.axis‖ :=
    (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) (e.vec s) _)
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, e.inner_vec_axis,
    real_inner_self_eq_norm_sq, e.norm_vec] at CS
  rw [e.norm_vec, mass,chord]
  field_simp
  linarith

private lemma dist_slope (x v : Plane) (hv : v ≠ 0) :
    Tendsto (fun T : ℝ => dist x (T • v) - dist 0 (T • v))
      atTop (𝓝 (- ⟪v,x⟫ / ‖v‖)) := by
  have hdist : Tendsto (fun T : ℝ => ‖v - T⁻¹ • x‖) atTop (𝓝 ‖v‖) := by
    simpa using (tendsto_const_nhds (x := v) |>.sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x)).norm
  have h : Tendsto (fun T : ℝ =>
      (T⁻¹ * ‖x‖^2 - 2 * ⟪v,x⟫) / (‖v - T⁻¹ • x‖ + ‖v‖))
      atTop (𝓝 ((0 * ‖x‖^2 - 2 * ⟪v,x⟫) / (‖v‖+‖v‖))) :=
    ((tendsto_inv_atTop_zero.mul_const _).sub_const _).div
      (hdist.add_const _) (by positivity)
  conv_rhs => rw [show - ⟪v,x⟫ / ‖v‖ =
    (0 * ‖x‖^2 - 2 * ⟪v,x⟫) / (‖v‖+‖v‖) by rw [← two_mul]; field_simp; ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [dist_comm, dist_eq_norm, dist_zero_left,
    show T • v - x = T • (v - T⁻¹ • x) by rw [smul_sub,smul_inv_smul₀ hT.ne'],
    norm_smul, norm_smul, Real.norm_of_nonneg hT.le]

  rw [div_eq_iff (by positivity), ← mul_sub, mul_assoc, mul_comm (_ - _), ← sq_sub_sq,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp; ring

namespace Cone

/-- Price slope from the triangle with origin, left and right edges. -/
lemma slope_width (C : Cone) (s : Pole) (d : ℝ) :
    let L := (C.edge .minus).vec s
    let R := (C.edge .plus).vec s
    Tendsto (fun T : ℝ =>
      meanWidth {d • s.axis, T • L,T • R} - meanWidth {0,T • L,T • R})
        atTop (𝓝 (d * C.arch)) := by
  intro L R
  let x := d • s.axis
  have h : d * C.arch = (- ⟪L,x⟫/‖L‖ + - ⟪R,x⟫/‖R‖)/2 := by
    unfold x L R
    rw [real_inner_smul_right,real_inner_smul_right,Edge.norm_vec,Edge.norm_vec,
      Edge.inner_vec_axis,Edge.inner_vec_axis,arch_eq]
    simp [edge,chord]; ring
  rw [h]
  refine (((dist_slope x L (Edge.vec_ne _ _)).add
    (dist_slope x R (Edge.vec_ne _ _))).div_const 2).congr fun T => ?_
  rw [Tensor.meanWidth_triple,Tensor.meanWidth_triple,
    dist_comm (T • R) (d • s.axis),dist_comm (T • R) 0]
  unfold x; ring


lemma midpoint (C : Cone) (s : Pole) :
    (C.edge .minus).vec s + (C.edge .plus).vec s = (C.l-C.h) • s.axis := by
  apply Complex.ext
  · simp [edge]
  · simp [edge]
    ring

/-- The other edge spans a strictly negative axial point. -/
lemma back (C : Cone) (D : ℝ) : ∀ᶠ (T : ℝ) in atTop, T * ((C.l-C.h)/2) < D := by
  have h : (C.l-C.h)/2 < 0 := by linarith [C.lt]
  filter_upwards [eventually_gt_atTop (D/((C.l-C.h)/2))] with T hT
  exact (div_lt_iff_of_neg h).mp hT

end Cone

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
