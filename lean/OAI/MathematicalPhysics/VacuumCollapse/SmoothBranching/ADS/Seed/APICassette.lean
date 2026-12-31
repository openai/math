module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial

/-!
# Two-pulse rectangle

Contract for the Bondi rectangle step. Cf. ADS (Black hole formation with a complete
exterior...), aseed §"Prescribing the two mass losses and the angular momentum",
"Solving inward from null infinity" (same mechanism, with impulsive mass change and
coefficient-space radial solution).

Compact metrics in end coordinates, with retarded time u optical and reciprocal radius v
along the generators. We do not insist on *area* radial coordinate during the pulses.
Instead we can gauge away even the leading mass anisotropy within each pulse, while keeping
the gap angular mode essential to the optics. This simplifies optics; the radial gauge
change fits entirely within the pulse thanks to a moment condition on the free shear.

The output includes:

* A family of rectangles ready for filling (`Drum`, including mass/angular tuning).
* More detailed precursor and gap angular momentum behavior, and control through
  the impulses (`Motion`). The impulse scale eps is infinitesimal.
* Each actual rectangle chosen in this argument can also be boosted in its early
  sector (`Primed`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff

open Ultra Matrix CEFE
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Longitude shift rate `-g(u,z)/g(z,z)` (z here meaning longitude slot).
Used at the reflection equator. -/
def drift (g : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  -bil (g z) Ax.dt (Ax.axis z) / bil (g z) (Ax.axis z) (Ax.axis z)

/-- Radial v-derivative. -/
def shearDrift (g : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  fderiv ℝ (drift g) z (tx 0 (dir (sp z)))

/-- Early metric conditions favoring radial separation.
With rotational and equatorial-reflection symmetry, at the equator
the u-time Hamiltonian term linear in longitudinal momentum is precisely
that momentum times `drift`. -/
structure Opening (t start strength : ℝ) (g : V 4 → Mat 4 4) : Prop where
  parity {z} : z ∈ harbor t → pull (g (turn z)) parityQ = g z
  axial {z} : z ∈ harbor t → ∀ a, pull (g (Ax.rot a z)) (Ax.rotM a) = g z
  opens {z} : z ∈ harbor t → z 3 = 0 → Align.v z ∈ Icc 0.25 0.42 →
    0 ≤ shearDrift g z ∧ (start ≤ z 0 → strength ≤ shearDrift g z)

/-- Model mass, across the pulse windows centered at 2U, 4U. -/
def pulseMass (U eps u : ℝ) : ℝ :=
  1 - Real.smoothTransition (0.5 + 2 * ((u - 2 * U) / eps ^ 2)) / 2
    - Real.smoothTransition (0.5 + 2 * ((u - 4 * U) / eps ^ 2)) / 2

/-- Estimates including the pulse-gap kick. Each impulse can be put in a window of
radius eps². Even during it, we can compare spatial jets to a spherical model.
Outside both windows we can compare all jets. -/
structure Motion (U : ℝ) (eps : Hy ℝ) (g : Hy (V 4 → Mat 4 4)) : Prop where
  launch : Ev (Opening (2 * U - eps ^ 2 / 2) (0.25 * U) (0.1 * eps ^ (2.2 : ℝ)) g)
  spatial {z : Hy (V 4)} : Ev (z ∈ harbor (10 * U)) →
    AllJetAt .base eps
      (fun x : V 3 => (g - vaidyaEnd (pulseMass U eps (z 0))) (tx (z 0) x)) (sp z)
  early {z : Hy (V 4)} :
    Ev (z ∈ harbor (10 * U) ∧ z 0 ≤ 2 * U - eps ^ 2) →
    AllJetAt .base (eps ^ (2.2 : ℝ)) (g - Align.schwEnd) z
  gap : ∃ J : ℝ, 0 < J ∧ ∀ z : Hy (V 4),
    Ev (z ∈ harbor (10 * U) ∧ z 0 ∈ Icc (2 * U + eps ^ 2) (4 * U - eps ^ 2)) →
    AllJetAt .base (eps ^ (2.2 : ℝ))
      (g - vaidyaEnd 0.5 - eps ^ 2 • tailEnd (vec4 0 0 0 (-J))) z
  late {z : Hy (V 4)} :
    Ev (z ∈ harbor (10 * U) ∧ 4 * U + eps ^ 2 ≤ z 0) →
    AllJetAt .base (eps ^ (2.1 : ℝ)) (g - vaidyaEnd 0) z

/-- Early boost on scale s (with small positive exponent b). -/
structure Windup (U : ℝ) (g : V 4 → Mat 4 4) (s : Hy ℝ) (b : ℝ)
    (boost : Hy (V 4 → Mat 4 4)) : Prop where
  sails : Ev (Sails (1.9 * U) boost)
  launch : Ev (Opening (1.9 * U) (s ^ b) (0.1 * s ^ (0.2 : ℝ)) boost)
  diff {z : Hy (V 4)} : Ev (z ∈ harbor (1.9 * U)) →
    TiltAt .base (s ^ (0.15 : ℝ)) (fun _ => (s ^ b)⁻¹) (boost - g) z

/-- Predicate on actual rectangle metrics: can boost the early rectangle
on a still smaller scale. -/
def Primed (U : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ s : Hy ℝ, Ev (0 < s) → s ≺ 1 →
  ∀ b ∈ Ioc (0 : ℝ) 1e-12, ∃ boost, Windup U g s b boost

/-- Two-pulse vacuum rectangle. For each sufficiently short time scale U and
infinitesimal pulse scale eps. -/
class CassetteAPI : Prop where
  pulse : ∀ᶠ U in 𝓝[>] (0 : ℝ),
    ∀ eps : Hy ℝ, Ev (0 < eps) → eps ≺ 1 →
    ∃ g : Hy (Tap → V 4 → Mat 4 4), Drum U eps g ∧
      (∀ p : Hy Tap, Motion U eps (g p)) ∧
      Ev (∀ p, Primed U (g p))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
