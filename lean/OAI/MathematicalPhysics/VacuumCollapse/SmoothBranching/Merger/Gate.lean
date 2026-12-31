module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateEinsteinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp

/-!
# E geometry for gate passage

Common stationary geometry needed for the expansion auxiliary
problem, both with characteristic and spacelike outer boundary.

For the verification in each geometry see `Merger.GateGeometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set BaseStation ECore World Gate Gate.Auxiliary

def pin [ECore] (t : ℝ) : V 4 := tx t (src t)

variable [Target] [BaseStation] [BiGauge] [ECore]

def site (rays : Set ((ℝ → V 4) × ℝ)) : Gate.Auxiliary.Site :=
  ⟨P, e, BiGauge.e, K, rays, pin⟩

class GateReady : Prop where
  station : ∃ rays, Station (order Target.r) (site rays)
  reg : Γ.Reg 1 univ
  gate : ∀ w : ℝ, 0 < w → ∃ G R, GateFit P e Γ pin G w ∧
    (∀ v, w ≤ v → ∀ b, rim ≤ b → GateChoice P e pin K v b R) ∧
    (∀ x : V 4, rim ≤ rad (sp x) → G.gap x ≤ 0 → R.rho x = 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
