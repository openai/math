module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Ward calculations: Euclidean motions

Elementary facts on prices and coordinate transformations, adapting
the symmetry (`Rotate`) conventions for use with field identities
and formal variational calculations at junctions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso

set_option autoImplicit false

public section
noncomputable section

open Cal ZoomCalc Matrix EE
open scoped ComplexConjugate

variable [Zoom] (i : Iso)

theorem affine_price : Price 0 i.m := by
  refine price_matrix_iff.mpr fun j k =>
    (Price.one (A := K)).of_abs_le ?_
  rw [← sq_le_sq]
  have h := Finset.single_le_sum (f := fun j => i.m j k * i.m j k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [one_pow, sq]
  refine h.trans_eq ?_
  change (i.mᵀ * i.m) k k = 1
  rw [i.orth, Matrix.one_apply_eq]

theorem affine_price_mc : Price 0 i.mc :=
  price_matrix_iff.mpr fun j k => (price_matrix_iff.mp i.affine_price j k).ofK

theorem affine_inverse_mc : i.mc⁻¹ = i.mcᵀ :=
  Matrix.inv_eq_left_inv i.orth_mc

theorem affine_unmat {p : ℝ} {b : KM} (h : Price p b) :
    Price p (i.unmat b) := by
  simpa only [zero_add, add_zero, unmat, mc_symm] using
    (i.symm.affine_price_mc.mul h).mul i.affine_price_mc

theorem affine_hol {U} : Hol i.pos U :=
  (Hol.id.linear i.m.mulVecLin).add (.const _)

theorem affine_nice (x : K4) : niceV i.pos x :=
  niceV_zoom.mpr ((HolAt.id.linear i.m.mulVecLin).add (.const _))

theorem affine_dif (x v : K4) : difZ i.pos x v = i.m *ᵥ v := by
  simpa only [add_zero] using!
    ((HasDifZ.id (x := x) (v := v)).linear i.m.mulVecLin |>.add (.const i.a)).difZ

variable [ZoomTheory]

theorem affine_Jac (x : K4) : Jac i.pos x = i.m := by
  ext a b
  change D b (fun x => i.pos x a) x = i.m a b
  rw [← (i.affine_nice x).difZ_D, i.affine_dif,
    Matrix.mulVec_single_one]
  rfl

theorem affine_jac (x : K4) : Spot.jac KC i.pos x = i.mc := by
  rw [Spot.jac, i.affine_Jac]
  rfl

theorem affine_chart (x : K4) : Spot.IsChartAt i.pos x := by
  refine ⟨i.affine_nice x, ?_⟩
  rw [i.affine_Jac]
  exact right_ne_zero_of_mul (by rw [← det_mul, i.orth, det_one]; exact one_ne_zero :
    i.mᵀ.det * i.m.det ≠ 0)

theorem affine_pull (g : MF) :
    Spot.pull i.pos g = i.pull g := by
  funext x
  rw [Spot.pull, i.affine_jac]
  rfl

theorem affine_pullDen (f : MF) :
    Spot.pullDen i.pos f = fun x => i.mc.det • i.pull f x := by
  funext x
  rw [Spot.pullDen, i.affine_jac, i.affine_inverse_mc, transpose_transpose]
  rfl

/-- Divergence of pulled tensor densities; for Euclidean motions there
is no need to include any determinant factors in the result. -/
theorem affine_div [EE.Theory] {x} {g f : MF}
    (hg : Spot.IsMetricAt g (i.pos x)) (hf : niceM f (i.pos x)) :
    Spot.divDen (i.pull g) (i.pull f) x = i.mcᵀ *ᵥ Spot.divDen g f (i.pos x) := by
  have chart := i.affine_chart x
  have h := chart.divDen_pull hg hf
  have h' := Spot.nice_pull chart.nice hf
  rw [i.affine_pull] at h'
  rw [i.affine_pull, i.affine_pullDen, i.affine_jac, i.affine_inverse_mc,
    (Spot.divDen_linear _).smul _ h'] at h
  have hn := chart.det_jac_ne KC
  rw [i.affine_jac] at hn
  exact smul_right_injective _ hn h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso
