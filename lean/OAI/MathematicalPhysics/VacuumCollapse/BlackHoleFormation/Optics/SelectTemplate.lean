module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Edge templates

Purely shape part of the input to threshold selection, separated here to
clarify what is needed to steer the last point of contact with the auxiliary
horizon while also making the first threshold generic.

There are three scales of construction:

* base: a round edge plus its first-order variation (`Template`);
* spinning: still with *fixed* exterior, with nonzero final spin and edge
  graphs roughly as in the template, the variation scaled by a small `τ`;
* physical: very close to the spinning case after restricting to a suitable
  parameter plane. Here the exterior too can vary; we will need a first-order secant property.

Each closeness can be expressed as a tolerance (for composition with other
parts of the construction). In the selection proof they play the role of
open neighborhoods in suitable function spaces.

The radial convention is *inverse* radius offset built into the Cartesian
chart of the exterior; thus moving into the region hidden behind the auxiliary horizon
corresponds to increasing that radius. Larger `b` will move the edge inward
relative to the horizon in every direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology

/-- Amplitude and steering parameters used on a compact set with room to spare;
the actual segments will be over a small disk with `N = 3`. -/
def box (N : ℕ) : Set (ℝ × V N) :=
  Icc (-2) 2 ×ˢ Metric.closedBall (0 : V N) 1

/-- A neighborhood to test the jets in the angular variable. -/
def layer : Set (V 3) := {n | rad n ∈ Icc 0.9 1.1}

def panel (N : ℕ) := box N ×ˢ layer

/-- Leading and first-order parts of the edge-radius graph, with a marked angle. -/
structure Template (N : ℕ) where
  f0 : ℝ → ℝ
  h : (ℝ × V N) × V 3 → ℝ
  n0 : V 3

variable {N : ℕ}

/-- Assumptions on a template.

* Leading round edge moves strictly inwards across the limiting horizon at 0.
* First-order displacement on the central member has a unique Morse minimum
  at the marked angle.
* First variations there in the steering parameters span 7-jets, and
  indeed have the requisite jet control on the whole sphere.
-/
structure Template.Valid (t : Template N) : Prop where
  f0_cd : ∀ b ∈ Icc (-2) 2, ContDiffAt ℝ 8 t.f0 b
  h_cd : ∀ z ∈ panel N, ContDiffAt ℝ 8 t.h z
  radius : ∀ b ∈ Icc (-2) 2, t.f0 b ∈ Ioo 0.49 0.5000001
  center : t.f0 0 = 1 / 2
  inward : ∀ b ∈ Icc (-2) 2, 0 < deriv t.f0 b
  peak : Peak (fun n => - t.h ((0, 0), n)) t.n0
  jets : JetControl.OnSphere 7 3 (fun v n =>
    fderiv ℝ (fun u => t.h ((0, u), n)) 0 v)

/-- Edge graph and address map to an earlier sphere.
Each case is a family depending on amplitude and steering parameters.
The address lets other parts of the proof read the contact label of an edge
point. -/
structure Patterns (N : ℕ) where
  f : (ℝ × V N) × V 3 → ℝ
  A : (ℝ × V N) × V 3 → V 3

namespace Patterns

variable (F : Patterns N)

/-- Profile measured at scale `τ`. -/
def profile (t : Template N) (τ : ℝ) :=
  fun z => (F.f z - t.f0 z.1.1) / τ

structure Reg : Prop where
  f_cd : ∀ z ∈ panel N, ContDiffAt ℝ 8 F.f z
  A_cd : ∀ z ∈ panel N, ContDiffAt ℝ 1 F.A z
  A_unit : ∀ w ∈ box N, ∀ n, rad n = 1 → rad (F.A (w, n)) = 1

/-- Estimate at the spinning scale. -/
structure Matches (t : Template N) (τ ε : ℝ) : Prop where
  f_est : ∀ z ∈ panel N, jnorm 8 (F.profile t τ - t.h) z ≤ ε
  A_est : ∀ z ∈ panel N, jnorm 1 (fun x => F.A x - dir x.2) z ≤ ε

/-- Coarse closeness, controlling edge and address jets. -/
structure Close (G : Patterns N) (ε : ℝ) : Prop where
  f_est : ∀ z ∈ panel N, jnorm 8 (F.f - G.f) z ≤ ε
  A_est : ∀ z ∈ panel N, jnorm 1 (F.A - G.A) z ≤ ε

end Patterns

/-- Restriction to an affine image in steering parameters. -/
structure Tilt (N : ℕ) where
  p : V N
  L : V 3 →L[ℝ] V N

def Tilt.Small (u : Tilt N) := ‖u.p‖ ≤ 0.1 ∧ ‖u.L‖ ≤ 0.1

def Tilt.map (u : Tilt N) (w : ℝ × V 3) : ℝ × V N :=
  (w.1, u.p + u.L w.2)

def Patterns.tilt (F : Patterns N) (u : Tilt N) : Patterns 3 where
  f z := F.f (u.map z.1, z.2)
  A z := F.A (u.map z.1, z.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
