module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateEinsteinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Plus

/-!
# Bulk readiness for the expansion auxiliary solver

The hypothesis required for Dissipation in place of a finite-ray
criterion: a strict whole-core damping certificate, plus the ramps for
artificial exterior damping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.BaseStation SmoothBranching.ECore SmoothBranching.Merger SmoothBranching.Gate

open scoped Matrix.Norms.Elementwise in
/-- A strict damping certificate, unaffected by changing
the zeroth-order coefficient of the wave equation. -/
def RobustCore (P : ℝ) (K : Set (V 4)) (p : V 4 → Coeff Einstein.Sym) (j : ℕ) : Prop :=
  ∀ p' : V 4 → Coeff Einstein.Sym, BiPer P p' → Continuous p' →
    (∀ x, (p' x).1 = (p x).1 ∧ (p' x).2.1 = (p x).2.1 ∧
      ∀ ξ : V 4, ∀ v : Einstein.Sym,
        (p' x).2.2 (0, fun i => ξ i • v) = (p x).2.2 (0, fun i => ξ i • v)) →
    SmoothBranching.Gate.Auxiliary.Core P K p' j

class BulkReady [Target] [Plus] [BaseStation] [BiGauge] [ECore] : Prop where
  lower : reserve Target.r ≤ Plus.j
  upper : Plus.j ≤ ⌈P⌉₊
  ramps : SmoothBranching.Gate.Auxiliary.Ramps P K (fun x => (e x)⁻¹)
  core : ∀ j ≤ Plus.j + 100, RobustCore P K
    (Einstein.metricCoeff ∘ SmoothBranching.Gate.Auxiliary.stationSample e BiGauge.e) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
