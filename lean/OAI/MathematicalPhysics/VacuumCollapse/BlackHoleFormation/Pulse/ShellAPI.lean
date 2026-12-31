module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Manifest
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.HandoffTarget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTankAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.RedInput

/-!
# Shell experiment output

The finite-dimensional templates and their spinning versions (`Mold`)
are chosen without any reference to the old solution which is later
to be fed in. They are accompanied by an approximation property: from
*any* supply of old cargos at a certain precision, one can get arbitrarily
close to the spinning template on the chosen parameter plane.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

open Optics

abbrev Manifest.patterns (m : Manifest) (a : V 3) : Patterns 3 :=
  m.tank.patterns a m.seed m.c

structure Mold (N : ℕ) where
  a : V 3
  τ : ℝ
  edge : Patterns N
  c : Chest

structure Mold.Good {N : ℕ} (M : Mold N) (k : ℕ) (Z : ℝ) (t : Template N) (ρ : ℝ) :
    Prop where
  τ : M.τ ∈ Ioc 0 ρ
  a : ‖M.a‖ ∈ Ioc 0 (ρ * M.τ)
  band : |t.n0 ⬝ᵥ dir M.a| ≤ 0.01
  reg : M.edge.Reg
  matches_template : M.edge.Matches t M.τ ρ
  late : M.c.Late ∞ Z
  near : Chest.Near k Z M.c (Chest.target M.a) (ρ * ‖M.a‖)

/-- Approximation tolerance in close-up of a mold. -/
structure Manifest.NearMold (m : Manifest) (k : ℕ) (Z : ℝ)
    {N : ℕ} (M : Mold N) (u : Optics.Tilt N) (tol : ℝ) : Prop where
  shape : (m.patterns M.a).Close (M.edge.tilt u) tol
  chest : Chest.FamilyNear k Z m.c (fun _ => M.c) tol

/-- Approximation property. -/
def Mold.Flexible {N : ℕ} (M : Mold N) (k : ℕ) (Z δ : ℝ) : Prop :=
  ∀ u : Optics.Tilt N, u.Small →
    ∃ n ≥ k, ∀ B, Cargo.Supply B n 0.99925 →
      ∀ mode (q : ℕ) (read : Manifest.Reader q), ∀ tol > 0,
        ∃ m : Manifest, m.Ready k Z δ M.a B mode read ∧ m.NearMold k Z M u tol

class ShellAPI : Prop where
  molds (k : ℕ) (hk : 10 ≤ k) (Z δ : ℝ) (hZ : 6 < Z) (hδ : 0 < δ) :
    ∃ N, ∃ t : Template N, t.Valid ∧
      ∀ ρ > 0, ∃ M : Mold N, M.Good k Z t ρ ∧ M.Flexible k Z δ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
