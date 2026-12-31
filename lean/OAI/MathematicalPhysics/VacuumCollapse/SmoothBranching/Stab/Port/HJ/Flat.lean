module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Geometry of short Hamilton passages

API for eikonal and transport construction as used in Hi and Hm (cf. V.I2.1).
Here we define the trajectories and the flat (ordinary point) version
of the construction. The through-tip version lives in `Crossing`.

We evolve in an **auxiliary** Hamilton time, not coordinate time, with
spacetime phase at launch. There is no requirement of exact characteristic
frequency, or even of symbolic microlocalization. One application to the
test parametrix is then to integrate in this auxiliary time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra
open Laser.Cross
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Principal := V 4 → Mat 4 4

def grad (f : V 4 → ℝ) (x : V 4) : V 4 :=
  fun i => pd i f x

/-- Hamilton rays for σ times the principal quadratic. Works on or off the
characteristic set. Uses ordinary (two-sided) derivatives also at endpoints.
The matrix will be symmetric in applications. -/
def Trajectory (A : Principal) (σ : ℝ) (x p : ℝ → V 4) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt x ((2 * σ) • (A (x s) *ᵥ p s)) s ∧
    HasDerivAt p ((-σ) • grad (fun y => p s ⬝ᵥ (A y *ᵥ p s)) (x s)) s

/-- Extend a pair of spacetime principal matrices trivially to the auxiliary
evolution. (No time component is added to the matrices.) -/
def lift (A : Hy (Bool → Principal)) : Pair (Mat 4 4) :=
  fun i z => A i (sp z)

/-- Background matching at a *standard* event. The C² limit and symmetry hold
on some neighborhood of this event. For local trajectories we will only need
the background unit condition at a single point plus this neighborhood. -/
def Matches (A : Hy Principal) (A₀ : Principal) (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, TendsCAt 2 uf (@A) A₀ y ∧
    ∀ᶠ z in uf ×ˢ 𝓝 y, (@A z.1 z.2).IsSymm

/-- Launch phase regularity in the halo of `x`; for short-time existence we
only need an upper bound K on its limiting Hessian. -/
def Launch (K : ℝ) (x p : V 4) (ξ : Hy (V 4 → ℝ)) : Prop :=
  (∃ ξ₀ : V 4 → ℝ, TendsCAt 2 uf (@ξ) ξ₀ x ∧ grad ξ₀ x = p ∧ ‖fderiv ℝ (grad ξ₀) x‖ ≤ K) ∧
  ∀ y : Hy (V 4), ‖y - x‖ ≺ 1 → AllJetAt .base 1 ξ y

/-- On this passage we can build a tight window (leaving the sheets and
weights fixed) with scalar phase, phase corrections and transport solvers.
We can use either the flat or red construction at this interface.
The input `W.core` is ignored. -/
def Ready (K : ℝ) (A : Hy (Bool → Principal)) (P : Passage) (W : Window) : Prop :=
  ∀ ξ : Hy (V 4 → ℝ), Launch K (P.x 0) (P.p 0) ξ →
  ∀ (b : Budget) {ι : Type} [Fintype ι] (c : Hy (V 4 → ι → ℂ)), Kick b (P.x 0) c →
    ∃ (core : Bool → Hy (V 5) → Prop) (φ : Pair ℝ),
      let W' := { W with core }
      W'.Tight P ∧ W'.Eikonal P (lift A) ξ φ ∧ W'.Transports P.σ b (velocity (lift A) φ) c

/-- Flat window on two copies (for instance the slow model and a fast
modification along the passage may be built on top of this). -/
def flatWindow (P : Passage) : Window where
  under := P.Halo
  lower := fun _ => False
  band := fun _ => True
  d := fun _ => 1
  w := fun _ => 1
  L := fun _ => 1
  core := fun _ _ => False

class FlatAPI : Prop where
  /-- Near an ordinary point. The background and launch phases need not be
uniformly smooth on an open set, just C² around the point and jet bounded in
the passage halo (and similarly for the launch). -/
  flat {A : Hy Principal} {A₀ : Principal} {x : V 4} (hm : Matches A A₀ x) (p : V 4) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (P : Passage), P.Good →
      Trajectory A₀ P.σ P.x P.p (Set.Icc 0 P.H) →
      dist (P.x 0) x < δ → dist (P.p 0) p < δ → P.H ≤ δ →
      (∀ z : Hy (V 5), P.Halo z → AllJetAt .base 1 A (sp z)) →
      Ready K (fun _ => A) P (flatWindow P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
