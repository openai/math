module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Reading ADM from the final charges

The output we need from spatial asymptotics is deliberately soft:
a `Voltmeter` reading the ADM four-vector as a functional of (final shear,
final second Weyl component on past null infinity) in the AP-inertial
frame. Two things matter: regularity under smooth variations of these
charges, and calibration on the Schwarzschild profile. No closed moment
formula is needed, since we design center families on the Schwarzschild line,
and for nearby families only need to preserve strict inequalities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open AP AP.Scri Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
sb_fix_matrix

namespace ADM
open SmoothBranching

abbrev Charge := Q → ℂ × ℂ

def Charge.Smooth (c : Charge) : Prop :=
  ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ c q

def Charge.Joint (c : ℝ × ℝ → Charge) : Prop :=
  ∀ z q, q ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry c) (z, q)

def Charge.Sch (c : Charge) (m : ℝ) : Prop :=
  ∀ q : Q, q ≠ 0 → c q = (0, (m : ℂ))

lemma Charge.Sch.congr {c d : Charge} {m : ℝ} (hc : c.Sch m)
    (h : ∀ q, q ≠ 0 → c q = d q) : d.Sch m :=
  fun q hq => (h q hq).symm.trans (hc q hq)

structure Voltmeter where
  read : Charge → Fin 4 → ℝ
  ext {c d} : (∀ q, q ≠ 0 → c q = d q) → read c = read d
  sch {c : Charge} {m : ℝ} : c.Sch m → read c = tx m 0
  smooth {c : ℝ × ℝ → Charge} (hc : Charge.Joint c) :
    ContDiff ℝ 1 (read ∘ c)

end ADM

namespace Spatial

/-- Charges at the near corner of the wedge. -/
def anchor (A : ℝ) (c : Chest) (q : Q) : Bill :=
  unemit 1 level c.S (5 * A, q) (c.u ((5 * A, 0), q))

/-- Continuation of the trace in chest coordinates. -/
def resumed (A : ℝ) (c : Chest) : Sky → State :=
  broadcast 1 level c.S (5 * A) (anchor A c)

end Spatial

/-- Limits on the resumed scri trace (anchored at 5A as in spatial continuation). -/
def Chest.finalCharge (c : Chest) (A : ℝ) : ADM.Charge :=
  fun q => limUnder atTop fun v =>
    (c.S (v, q), (Spatial.resumed A c (v, q)).ψ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
