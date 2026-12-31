module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Sky
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

open Stabilization

/-!
# Readings along light rays

`phase` tests a perturbation by integrating the negative Hamiltonian variation
on current light ray. Typically the integral runs schematically from
entry to event (from one chamber boundary or from past infinity).

`raytest` tests a dual by outgoing stress. Typically the integral
runs from event to exit (or to future infinity). We normalize it
so the interval from event to testing time pays a physical squared
scale ratio event/current.

The intervals are sets of chamber-clock times. Inputs `g` (metric) and
`q` (reduced field) are in chamber normalization.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
namespace Pigment
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab
open Set Filter MeasureTheory
open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-- Outgoing stress as acceleration, per unit weight in a ray integral.
Matches `Scope.emitCoef`, evaluated at current ray location and duration d. -/
def stress (g : Met) (q : V 4 → G) (d : ℝ) (z : Sky) : G :=
  (2 * Real.exp (2 * d)) • ((Reduced.normE (q z.1))⁻¹ *ᵥ Sky.src g z)

def phase (g : Met) (q v : V 4 → G) (I : Set ℝ) (z : Sky) : ℝ :=
  ∫ t in I, Sky.rhs g (Sky.variation q v) (z.atTime g t)

structure PhaseOK (g : Met) (q v : V 4 → G) (I : Set ℝ) (z : Sky) : Prop where
  lives : ∀ t ∈ I, Lives g z.t z.phase t
  int : IntegrableOn (fun t => Sky.rhs g (Sky.variation q v) (z.atTime g t)) I

/-- c is +1 for shrinking, -1 for expanding. -/
def raytest (c : ℝ) (g : Met) (q w : V 4 → G) (I : Set ℝ) (z : Sky) : ℝ :=
  ∫ t in I, w (z.atTime g t).1 ⬝ᵥ stress g q (c * (t - z.t)) (z.atTime g t)

structure RaytestOK (c : ℝ) (g : Met) (q w : V 4 → G) (I : Set ℝ) (z : Sky) : Prop where
  lives : ∀ t ∈ I, Lives g z.t z.phase t
  int : IntegrableOn (fun t => w (z.atTime g t).1 ⬝ᵥ stress g q (c * (t - z.t)) (z.atTime g t)) I

end Pigment
end

namespace Iris
open Stabilization.Branching Stabilization.Branching.Stab

open Set SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped FastInstances

local notation "Q" => V 4 → Ten ℝ

/-- Full past reading for IV Hp1.2. In shrinking orientation with twist
near exp(2P), the variations decay exponentially to the past and the
corner term in the macro port formula vanishes at infinity. -/
abbrev past (g : Met) (u v : Q) (z : Sky) : ℝ :=
  Pigment.phase g u v (Iic z.t) z

abbrev PastOK (g : Met) (u v : Q) (z : Sky) : Prop :=
  Pigment.PhaseOK g u v (Iic z.t) z

end Iris

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
