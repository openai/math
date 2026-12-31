module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

-- end internal

/-!
# Divergence formulas

Writing geometric divergences in coordinate divergence form with
metric volume density. For a covariant 2-tensor the formula here
(`dens_div2_raise`) uses its contravariant density with indices raised.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped TensRing

variable {d : ℕ}

namespace Mat

theorem dens_pos {g : Mat d} (hd : g.det ≠ 0) : 0 < g.dens := /-impl-/
  Real.sqrt_pos.mpr (abs_pos.mpr hd)

theorem dens_sq (g : Mat d) : g.dens ^ 2 = |g.det| := /-impl-/
  Real.sq_sqrt (abs_nonneg _)

theorem dens_pull (g A : Mat d) : (g.pull A).dens = |A.det| * g.dens := /-impl-/ by
  rw [dens, det_pull, abs_mul, abs_sq,
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
  rfl

end Mat

variable {g : X d → Mat d} {x : X d}

theorem christ_trace (hg : MetricAt 1 g x) (i : Fin d) :
    ∑ j, christ g x j i j = (g x).trace (pd i g x) / 2 := /-impl-/ by
  unfold christ Mat.trace
  tens_ring [hg.isMetric.inv.symm]

theorem pd_dens_christ (hg : MetricAt 1 g x) (i : Fin d) :
    pd i (fun y => (g y).dens) x = (g x).dens * ∑ j, christ g x j i j := /-impl-/ by
  rw [pd_dens i (hg.reg.diff le_rfl) hg.det, christ_trace hg]
  unfold Mat.tr Mat.mm Mat.trace
  tens_ring [hg.isMetric.inv.symm]

theorem dens_divV {V : X d → X d} (hg : MetricAt 1 g x) (hV : CAt 1 V x) :
    (g x).dens * divV g V x = ∑ i, pd i (fun y => (g y).dens * V y i) x := /-impl-/ by
  unfold divV Mat.tr nablaV
  simp only [pd_mul _ (hg.reg.dens hg.det).diff1 (differentiableAt_pi.mp hV.diff1 _),
    pd_apply _ hV.diff1]
  tens_ring [pd_dens_christ hg, christ_symm hg]

theorem dens_box {f : X d → ℝ} (hg : MetricAt 1 g x) (hf : CAt 2 f x) :
    (g x).dens * box g f x =
      ∑ i, pd i (fun y => (g y).dens * gradVec g f y i) x := /-impl-/ by
  rw [← divV_gradVec hg hf]
  exact dens_divV hg (gradVec_reg hg.reg hg.det hf)

theorem dens_div2_raise {T : X d → Mat d} (hg : MetricAt 1 g x) (hT : CAt 1 T x)
    (i : Fin d) :
    let S := fun y => (g y).dens • (g y).inv.mm ((T y).mm (g y).inv)
    (g x).dens * (g x).inv.mv (div2 g T x) i =
      (∑ j, pd j S x j i) + ∑ j, ∑ k, christ g x i j k * S x j k := /-impl-/ by
  dsimp only
  have I := hg.reg.matInv hg.det
  have R := hT.mm I
  simp only [pd_smul _ (hg.reg.dens hg.det).diff1 (I.mm R).diff1,
    pd_mm _ I.diff1 R.diff1, pd_mm _ hT.diff1 I.diff1, Mat.mm_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold Mat.mv div2 nabla2 Mat.mm
  tens_ring [pd_dens_christ hg, pd_metric_inv hg, christ_symm hg, hg.isMetric.inv.symm]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
