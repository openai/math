module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Comoving chart and cotangent lift

Interface `com` / `uncom` to `Ray.ChartAt`. On each time slice the lift
acts by the spatial dilation (plus center), with inverse dilation
on momenta.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

noncomputable section

open Ray Cyl Filter

variable (o : X 3) (b : Rates) (c : ℝ)

-- begin internal

private theorem jac_uncom_com (x : X 4) :
    (jac (uncom o b c) (com o b c x)).mm (jac (com o b c) x) = Mat.one 4 := by
  rw [← jac_comp ((uncom_reg o b c _).diff le_top) ((com_reg o b c _).diff le_top),
    show uncom o b c ∘ com o b c = id by ext; simp, jac_id]

-- end internal

theorem jac_inv_com (x : X 4) :
    (jac (com o b c) x).inv = jac (uncom o b c) (com o b c x) := /-impl-/
  Mat.inv_eq_left_inv (jac_uncom_com ..)

theorem chart_com (x : X 4) {k : ℕ∞} : ChartAt k (com o b c) x := /-impl-/
  ⟨(com_reg o b c _).lower le_top, Eventually.of_forall (time_com o b c),
    Mat.det_ne_of_left_inv (jac_uncom_com ..)⟩

theorem chart_uncom (x : X 4) {k : ℕ∞} : ChartAt k (uncom o b c) x := /-impl-/ by
  have j := jac_uncom_com o b c (uncom o b c x)
  rw [com_uncom] at j
  exact ⟨(uncom_reg o b c _).lower le_top, Eventually.of_forall (time_uncom o b c),
    Mat.det_ne_of_right_inv j⟩

theorem cot_com_at (t : ℝ) (z : Phase 3) :
    cot (com o b c) t z =
      (o + dil b (depth b c t) z.1, dil b (depth b c t)⁻¹ z.2) := /-impl-/ by
  have h := chart_com (k := ⊤) o b c (event t z)
  let d := depth b c t
  let A := (jac (com o b c) (event t z)).slice
  have det : A.tp.det ≠ 0 := by simpa [A, h.slice_det] using h.det
  have mul (j i : Fin 3) :
      A j i = if j = i then d ^ wt b i else 0 := by
    simp [A, Mat.slice, jac_apply, pd_com_succ, Pi.single_apply, event, d]
  have mv : A.tp.mv (dil b d⁻¹ z.2) = z.2 := by
    ext i
    have pos : 0 < d := depth_pos b c t
    have nz : d ^ wt b i ≠ 0 := (Real.rpow_pos_of_pos pos _).ne'
    simp [Mat.mv, Mat.tp, mul, dil, Real.inv_rpow pos.le, ← mul_assoc, nz]
  rw [cot, Ray.lift, jac_slice ((com_reg o b c _).diff le_top), Mat.tp_inv]
  apply Prod.ext
  · simp [Ray.slice, tail_com]
  · exact Mat.mv_injective det ((Mat.mv_inv_mv det _).trans mv.symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
