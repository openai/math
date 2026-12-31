module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CalLaunchPoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Interior chamber alignment

To replay a frozen calibration movie, we need every late ticket close to the
common anchor, and stationary prescriptions for the local gauge matching
those of the interior movie camera. We also record the cost rule for obtaining
`Launch.ReadyToSplice`, as given by the anchor's proximity to the splice
witness at the generic station.

This assembles precisely these anchor properties; given the CPU contracts
we will separately show *movie* alignment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
public section

open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.Param SmoothBranching.PDE SmoothBranching.EAlg SmoothBranching.Stab
open scoped ContDiff Matrix.Norms.Elementwise

class AnchorI [Target] [Bench] [Scope] [Stock] [Cal.Device] [Cal.Program] [Anchor] : Prop where
  base : Std TicketLvl Anchor.base
  gauge : Std TicketLvl Anchor.gauge
  ok : Ev (fun [_] => @BaseOK Anchor.base)
  cd : Ev (∀ x : V 4, rad (sp x) ≤ 0.1325 →
    ContDiffAt ℝ (Merger.reserve Target.r) Anchor.base.i x)
  sliced : Ev (∀ p ∈ Launch.seam, Sliced (@BaseStation.gi Anchor.base p))
  smooth : Ev (∀ p ∈ Launch.seam, ContDiffAt ℝ ∞ Anchor.gauge.i p)
  period : Ev (Anchor.base.P = Scope.P working)
  setup : Ev (Anchor.gauge.i = (Scope.scene working).setup.localS.uncurry)
  close {q : Hy Req} (lat : IsLate q) {δ : Hy ℝ}
      (std : Std TicketLvl δ) (pos : Ev (0 < δ)) :
    Ev (CBall (Merger.reserve Target.r) {p | rad (sp p) ≤ 0.1325}
      (Reduced.decode ∘ (Scope.u (factory q)).uncurry - Anchor.base.i) δ)
  rule : ∃ cost : Hy (ℕ → ℕ → ℕ → ℕ), Std YY cost ∧ Ev (fun [_] => @Cal.SeamRule _ Anchor.base cost)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
