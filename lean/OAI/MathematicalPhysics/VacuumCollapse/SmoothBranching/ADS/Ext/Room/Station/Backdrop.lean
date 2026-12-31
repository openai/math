module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Guarantees required of the ground solution

* Source and response bounds for the solver interfaces. These are
  raw bounds; in particular, they will persist *across* yearly
  renewals. (New edits will have very summable costs there.)
* Regularity, metric bounds in zoom, and vanishing of an initial
  constraint in zoom.

Geometric placement and extra conormal regularity used in licensing
programs are requested separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open Stage Ell EE.Spot Silo

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

structure Ground.Checked [Respond] (g : Ground ℝ) (θ : ℝ) : Prop where
  allowed : Allowed 0.01 (g.h ^ (0.05 : ℝ)) g.h g.a 0 g.S g.H
  separate : SourceM g.SD
  source_support : Function.support g.S ⊆ rawShell 0.29
  large_support : Function.support g.SD ⊆ rawShell 0.29
  gauge_support : Function.support g.H ⊆ rawShell 0.29
  inner : ∀ x, Ax.srad x ≤ 2.8 → g.H x = 0
  small : Y 0.01 g.h (θ ^ (10 ^ 12 : ℕ)) (g.S - g.SD)
  nominal : NomCap g.h g.a θ (g.cr 0 g.S)
  venue : Set.EqOn g.venue (g.cr 0 g.S) (rawShell 0.39)

structure Ground.Open [Zoom] (g : Hy (Ground ℝ)) (e : ℝ) : Prop where
  source : RateZ g.S (Set.univ : Set (KV 4)) (-e) e
  large : RateZ g.SD (Set.univ : Set (KV 4)) (-e) e
  gauge : RateZ g.H (Set.univ : Set (KV 4)) (-e) e
  venue : TameZ g.venue (Set.univ : Set (KV 4))
  warm : Warm e ∅ (Ground.shadow g).venue
  wholesome : ∀ x, Wholesome 1e-6 ((Ground.shadow g).venue x)

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]

class BackdropFit [Respond] : Prop where
  checked : Ev (dawnGround.Checked clearance)
  isOpen : Ground.Open dawnGround clearanceFee
  div : divDen dawnVenueK dawnGroundK.S = 0

open Stage.Scenario

class BackdropNoon [Script] : Prop where
  isOpen [Zoom] [Desk] [Desk.Compact] [Scenario] :
    lane = .main → Ground.Open point.ground worldFee

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
