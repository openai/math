module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.Notice

/-!
# Gauge offsets at past timelike infinity

The charge mass `Bill.mass` accumulates angular flux but starts with an
offset even on flat space. This file specifies the part of the balance law
prior to the AP slab. We express it in differential form: the cut mass
accrues by pure flux in the AP-inertial frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open AP AP.Scri Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
sb_fix_matrix

namespace AP.Scri.Bridge

variable (B : Bridge)

/-- Inhomogeneous term in shear transformation, independent of cut time
when the `Inertial` condition holds. -/
def baseShear (q : Q) : ℂ :=
  -pack q (ahess (B.decode 0) (n q))

/-- Inhomogeneous term in accumulated mass. -/
def baseMass (q : Q) : ℝ :=
  - (eth (eth B.baseShear) q).re

/-- Hessian correction independent of cut time. -/
def Inertial : Prop :=
  ∀ t, ∀ q : Q, q ≠ 0 → pack q (ahess (B.decode t) (n q)) = -B.baseShear q

/-- Balance law up to a cut, in ordinary advanced time. -/
def Ancient (x : Notice) (a : ℝ) (bill : Q → Bill) : Prop :=
  ∀ q : Q, q ≠ 0 → ∃ m : ℝ → ℝ, Tendsto m atBot (𝓝 (B.baseMass q)) ∧
    (∀ v ≤ a, HasDerivAt m (flux level (B.aimed x.σ straight) (v,q)) v) ∧
    m a = (bill q).mass

end AP.Scri.Bridge

namespace ADM

/-- Stability of the balance law. -/
class OffsetAPI : Prop where
  limit {B : Bridge} (hB : B.Good) (h : B.Inertial)
    {a : ℝ} {x : Notice} {b : Q → Bill} {y : ℕ → Notice} {c : ℕ → Q → Bill}
    (hx : x.Good) (hs : x.f.Schwartz)
    (hy : Tendsto (fun i => (y i).f - x.f) atTop newsSmall)
    (hc : ∀ q, q ≠ 0 → Tendsto (fun i => (c i q).mass) atTop (𝓝 (b q).mass))
    (hseq : ∀ᶠ i in atTop, (y i).Good ∧ B.Ancient (y i) a (c i)) :
    B.Ancient x a b

end ADM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
