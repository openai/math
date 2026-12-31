module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Length rescaling of end coordinates

`zoom D` scales only the spatial coordinates.
`scaled D` is pullback of the metric with an additional `D⁻²`.

In optical coordinates `projectBasic u y n`, spacetime coordinates are
`(u y, −u n)`, so zoom effects `u ↦ D u`, `y ↦ y/D` (`zoom_basic`).
Scaling the physical metric then corresponds simply to pulling
back the conformal metric (`phys_zoom`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {D : ℝ}

lemma zoom_zero (D : ℝ) (x : X 4) : zoom D x 0 = x 0 := rfl

lemma zoom_tail (D : ℝ) (x : X 4) : X.tail (zoom D x) = D • X.tail x := by simp [zoom]

lemma zoom_cons (D t : ℝ) (x : X 3) : zoom D (X.cons t x) = X.cons t (D • x) := by simp [zoom]

lemma zoom_one (x : X 4) : zoom 1 x = x := by simp [zoom]

lemma zoom_mul (D E : ℝ) (x : X 4) : zoom (D * E) x = zoom D (zoom E x) := by
  simp [zoom, mul_smul]

lemma ret_zoom (hd : 0 < D) (x : X 4) : ret (zoom D x) = D * ret x := by
  simp [ret, zoom_tail, len_smul, abs_of_pos hd]

lemma uncY_zoom (hd : 0 < D) (x : X 4) : uncY (zoom D x) = uncY x / D := by
  rw [uncY, uncY, zoom_zero, ret_zoom hd, mul_comm D, div_mul_eq_div_div]

lemma zoom_basic (hd : D ≠ 0) (u y : ℝ) (n : X 3) :
    zoom D (projectBasic u y n) = projectBasic (D * u) (y / D) n := by
  rw [projectBasic, projectBasic, zoom_cons, smul_smul, mul_neg]
  congr 1
  field_simp

lemma zoom_reg (x : ℝ × X 4) : CAt ⊤ (fun p => zoom p.1 p.2) x := by
  unfold CAt zoom
  fun_prop

lemma zoom_slice_reg (D : ℝ) (x : X 4) : CAt ⊤ (zoom D) x :=
  (zoom_reg _).comp (f := fun x => (D, x)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma zoom_diff (D : ℝ) (x : X 4) : DifferentiableAt ℝ (zoom D) x :=
  (zoom_slice_reg D x).differentiableAt (by simp)

lemma jac_zoom_mv (D : ℝ) (x v : X 4) : (jac (zoom D) x).mv v = zoom D v := by
  have ht : DifferentiableAt ℝ X.tail x := by fun_prop
  have dt : fderiv ℝ X.tail x v = X.tail v := by
    simpa using X.fderiv_tail (differentiableAt_id (x := x)) v
  rw [jac_mv]
  unfold zoom
  refine (X.fderiv_cons (differentiableAt_apply 0 x) (ht.const_smul D) v).trans ?_
  rw [(hasFDerivAt_apply 0 x).fderiv, fderiv_const_smul ht]
  simp [dt]

lemma det_zoom_ne (hd : D ≠ 0) (x : X 4) : (jac (zoom D) x).det ≠ 0 := by
  apply Mat.det_ne_iff.mpr
  intro v w h
  have := congrArg (zoom D⁻¹) h
  simpa only [jac_zoom_mv, ← zoom_mul, inv_mul_cancel₀ hd, zoom_one] using this

lemma phys_zoom (hd : 0 < D) (h : X 4 → Mat 4) :
    Opt.phys (pullMetric (zoom D) h) = scaled D (Opt.phys h) := by
  funext x
  rw [Opt.phys, scaled, Pi.smul_apply, pullMetric, pullMetric, Opt.phys, uncY_zoom hd,
    Mat.smul_pull, smul_smul]
  congr 1
  rw [inv_div, div_eq_mul_inv, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

lemma scaled_one (h : X 4 → Mat 4) : scaled 1 h = h := by
  have : zoom 1 = id := funext zoom_one
  funext x
  simp [scaled, this, pullMetric]

lemma scaled_mul (D E : ℝ) (h : X 4 → Mat 4) :
    scaled (D * E) h = scaled E (scaled D h) := by
  have : zoom (D * E) = zoom D ∘ zoom E := funext (zoom_mul D E)
  funext x
  simp only [scaled, pullMetric, Pi.smul_apply, this,
    jac_comp (zoom_diff D _) (zoom_diff E _), Function.comp_apply,
    Mat.pull_mm, Mat.smul_pull, smul_smul, mul_pow, mul_inv_rev]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
