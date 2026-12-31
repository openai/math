module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Short
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinMoreDefs

/-! # Prescribing the energy and rotational moment of a pulse -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

/-- Qualitative conditions on a unit-duration pulse profile. The angular
argument zero is a dummy in the formalism; quiet and energy identities
will be arranged to hold there too, to simplify rewriting. -/
structure Profile (H : Beam) : Prop where
  quiet (v) : v ∉ Ioo 0.4 0.6 → ∀ u, H (v,u) = 0
  weight : Weight 2 H
  cd (p : Sky) : p.2 ≠ 0 → ContDiffAt ℝ ∞ H p

class ProfileTheory : Prop where
  /-- Unit-energy profile; multiplying by any real angular amplitude.
  Also works with tilting outside the active part of the pulse. -/
  unit : ∃ H, Profile H ∧ ∀ L : Tilt, (∀ v ∈ Icc 0.4 0.6, L v = (1,0)) →
    ∀ (a : Q → ℝ) (u : Q), energy L (fun p => a p.2 * H p) u = a u ^ 2
  /-- Profile of positive constant energy, engineered so that the
  final third charge is purely axial. The axis vector can be specified
  arbitrarily; the positive coefficient `k` is an output. Statement for
  the scaled pulse in stretched coordinates, entering from a rest mass.
  No asymptotic error. -/
  spin (axis : V 3) {μ : ℝ} : 0 < μ →
    ∃ (k : ℝ) (_ : 0 < k) (H : Beam), Profile H ∧ (∀ u, energy level H u = μ) ∧
      ∀ (e m : ℝ) (u : Q), u ≠ 0 →
      (pay e level (e • H) 0 (fun _ => (e^2*m,0,0)) (1,u)).third =
        (e:ℂ)^3 * (k:ℂ) * axial axis u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
