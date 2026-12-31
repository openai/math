module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm

/-!
# Delivering low junction fields

After meeting wavelength-grade and placement obligations in the
raw solve, we have a metric for studio calls, and the raw density
and Ward readouts correctly reflect even the **restored**
effective densities. This gives input for recovery (ADS `jbelt`,
station solve).

Here we record the contract linking the raw solver to the
hypotheses of that recovery. In particular, it takes care of
the physical comparisons as well as passing the Ward identity.
We retain geometric and spectral placement for later rescue;
there is no need in the contract to specify the metric of
the call by an explicit formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

open Pod Recovery

/-- Delivery from a warm solve with the stated price commitments. -/
class WardLow [Request] [Design] [Forecast] : Prop where
  delivery [Zoom] {s : Stage} {c : Chamber} {b : Book} {R : Drive s b} {z : ℝ} {j : Metric} :
    R.Running c z j → Report s R.row →
    ∃ t : c.silent.Take Token, c.Dry t ∧ c.Doze s R.G t.g0 ∧
      c.Cargo s R.speed (s.m.v 241.26) (0.343 * s.w) s.lastBand (t.g0 - c.lead.g 0) ∧
      Delivery s R.G c (cap c) R.speed (R.tree c) (R.defect c) t.g0 t.F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
