module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationDiagonal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Stage

/-!
# Obtaining the base tests from calibration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

open SmoothBranching

open Filter SmoothBranching.Slope SmoothBranching.Emitter SmoothBranching.Emitter.Facet

/-- Requesting the base tests from the calibrated site at the short period. -/
public class CalibrationAPI : Prop where
  setup [BaseStation] {z : Z} {κ a b : ℝ}
    (hp : Porch World.disk BaseStation.P BaseStation.gi z κ a b) : Setup

public theorem calibration [Slope.API] [AffAPI] [ContactAPI] [JacobiAnalysis] :
    CalibrationAPI where
  setup := by
    intro _ z κ a b hp
    constructor
    filter_upwards [hp.deck] with n h
    rintro str rfl
    let p : Profile := ⟨World.disk, Stride.T, z.1, 2-κ⟩
    have d := h.bench (p := p) rfl rfl
    refine ⟨⟨p, _, rfl, rfl, rfl, d.good.toGoodBasic, ?_, d.curvature⟩,
      ⟨JacobiAnalysis.noFlatTide d.good d.test d.slices⟩⟩
    change theta BaseStation.gi 0 z (Stride.reps * BaseStation.P) < Real.exp (-p.P)
    rw [h.rate, Real.exp_lt_exp]
    have hk : κ-2 < -1 := sub_lt_iff_lt_add.mpr (h.weights.κ_lt.trans (by norm_num))
    simpa only [mul_neg_one] using! mul_lt_mul_of_pos_left hk h.pos

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Emit.calibration
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
