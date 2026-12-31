module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Refrain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.API

/-!
# Interior service with an asymptotic echo

As in `Interior.API`, we take arbitrary nearby smooth metric data
(no compatibility conditions here) to the solution of a local problem,
exact with a delay condition. Unlike the moving-calendar case:

* The accuracy does **not** improve with depth. Instead, the solution itself
tracks the base station uniformly deep into the chamber. This tracking
estimate is only through a fixed, high finite order.
* We compare the solution with any of its peers at a given launch index,
at the same phase up to a full return. There is exponential synchronization.
Thus we can retain deep asymptotic information at each fixed launch.

In this construction `BiSeries` is purely to record reference germs,
not to prototype the full interior solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Interior SmoothBranching.Interior.Service
open scoped Topology ContDiff Matrix.Norms.Elementwise

@[expose] def chamberTail : Filter (V 4) :=
  comap (fun x : V 4 => x 0) atTop ⊓ principal {x | sp x ∈ disk}

class LocalAPI [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [Service] [Refrain] :
    Prop where
  margin_pos : 0 < margin
  margin_lt : margin < BaseStation.P
  budget : Tendsto (fun n => Scene.h n ^ Scene.q) atTop (𝓝 0)
  base_cd : ∀ x : V 4, sp x ∈ disk → ContDiffAt ℝ (Merger.reserve Target.r) BaseStation.i x
  exact : ∀ n r, Ready n r → Exact r (run n r)
  drift : ∀ n r, ContDiff ℝ ∞ (run n r).c ∧ ∀ t < margin, (run n r).c t = 0
  drift_small : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r t,
    jnorm (Merger.reserve Target.r) (deriv (run n r).c) t ≤ ε
  close : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r x, x ∈ tube →
    ContDiffAt ℝ ∞ (run n r).u x ∧
    jnorm (Merger.reserve Target.r) ((run n r).u - BaseStation.i) x ≤ ε
  echo [Stride] : ∀ n r s T, T = 0 ∨ T = Refrain.T n →
    Decay chamberTail (fun x => x 0)
      (fun x => (run n r).u x - (run n s).u (x + tx T 0)) ∧
    Decay atTop id (fun t => deriv (run n r).c t - deriv (run n s).c (t + T))
  /-- In addition to tracking through a preassigned order,
  we have bounded jets up to a late target that can far exceed
  that order. No uniformity of constants required. We use the
  station period as a ceiling for the late target. -/
  higher : ∀ n r, ∃ C,
    (∀ x ∈ tube, jnorm (⌈BaseStation.P⌉₊ + 100) (run n r).u x ≤ C) ∧
    ∀ t, jnorm (⌈BaseStation.P⌉₊ + 100) (deriv (run n r).c) t ≤ C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
