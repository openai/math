module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Input needed for the redshift stage

An old solution delivers a sequence of quiet cargos. The relevant outgoing
strip has thickness proportional to the old length scale ε and lies near a
fixed radius (2m). Beyond some depth, the incoming datum may already be a
cutoff extension of what the old solution gives. All we need about its size
is smallness after rescaling on this strip. In particular we do not ask for
a rate relative to ε.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP
open scoped Topology

/-- The incoming datum vanishes through radius 2m. -/
def Quiet (c : Cargo) (m : ℝ) : Prop :=
  ∀ w ∈ Icc 0 (2*m)⁻¹, ∀ u : Q, u ≠ 0 → c.inlet.left (w,u) = 0

/-- Edge, in a rescaled coordinate along the initial face. -/
def depth (c : Cargo) (m η : ℝ) (n : V 3) : ℝ :=
  (2*m - (c.edge (dir n))⁻¹) / η

/-- Incoming datum in that coordinate, with corresponding rescaling. -/
def scaled (c : Cargo) (m η : ℝ) (z : ℝ × Q) : ℂ :=
  (η : ℂ)^2 * c.inlet.left ((2*m - η*z.1)⁻¹, z.2)

/-- Availability in a given class B of a redshift input sequence. -/
def Supply (B : Set Cargo) (k : ℕ) (m : ℝ) : Prop :=
  ∃ x : ℕ → Cargo,
    (∀ᶠ i in atTop, x i ∈ B ∧ (x i).Good k ∧ (x i).Composed ∧ (x i).Quiet m) ∧
    Tendsto (fun i => (x i).ε) atTop (𝓝 0) ∧
    (∃ D : V 3 → ℝ, ∀ n, rad n = 1 →
      TendsCAt k atTop (fun i => (x i).depth m (x i).ε) D n) ∧
    ∀ z : ℝ × Q, z.2 ≠ 0 →
      TendsCAt k atTop (fun i => (x i).scaled m (x i).ε) (fun _ => 0) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo
