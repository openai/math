module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRecoveryKit

/-!
# Threshold for rescue

Components of the target through the last junction step, which raises
accuracy considerably after the first recovery. Compare ADS
`jbelt`, rescue; and `dstations`, raising through the station. Here
we aim for two through-accuracies by using a suitable *surrogate*
residual throughout.

* `Chamber.Live` for eligibility, program pay and support;
* `Chamber.Tapped` to express slot testing through a threshold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc D
open Raw (PriceOn)
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] (c : Chamber) (s : Stage)

/-- Allowed supports in the program slots. -/
abbrev Allow := c.full.Slot → Set K4

structure Plays (A : c.Allow) (f : c.full.Program) : Prop where
  paired : c.full.PairedProgram f f
  wide (i) : UniformZ c.gauge (fun q : Sky × K4 => f i (q.1.turn.pos q.2))
  price (i) : Price (16 * c.p) (f i)
  periodic (a) : Period s a → ∀ i X, f i (a.turn.pos X) = f i X
  support (i X) : f i X ≠ 0 → X ∈ A i

/-- Qualified after freezing the spectator. -/
structure Live (A : c.Allow) (w : Wind c.full) : Prop where
  wears : c.Wears s (w.g 0)
  plays : c.Plays s A (w.f 0)

/-- Cutoff for retaining residual. -/
def shadow (x : K) : K := K.smoothTransition ((x / c.xJ - 0.9) / 0.02)

/-- Surrogate residual, less the retained portion from ingress. -/
def arrears (w : Wind c.full) : MF := fun X =>
  (w.take 0).F1 X - c.shadow (c.ann.level X) • (c.lead.take 0).F1 X

/-- Slot testing a pulled expense. -/
def Tapped (p : ℝ) (T : MF) : Prop :=
  let Ω := c.Cradle s (0.9 * s.front)
  ∃ H, Recoil.Split s Ω T H ∧
    PriceOn Ω p (keepOff 2 (T-H)) ∧ PriceOn Ω p (keepOff 1 H)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
