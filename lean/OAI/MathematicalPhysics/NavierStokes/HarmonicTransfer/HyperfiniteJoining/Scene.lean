module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scope
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.Analysis.AsymptoticField.Flow.Room

/-!
# Packing stage interfaces

`Scene` describes a short shot or sequence thereof;
`Ribbon` an auxiliary tag;
`Reel` a family of scenes varying in the strength;
`Harvest`, `Ambient` two kinds of results to use beyond the stage.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Short shots on a timeline

In Part II, the compressed packing program (folds, turn-tip stretches,
winding) contains arbitrarily many consecutive pieces, e.g. elementary
synthesis pulses in a symmetrizing traversal. `Scene` is a verification
interface for one or many of these pieces, in the Eulerian variables.
It tracks

* the raw equation and spatial localization;
* coarse spacetime regularity for differentiation and for uniqueness
  across seams;
* a possibly much better time rate for the far field.

Sharper far-field amplitude estimates are added separately. Each piece may be
run in either direction and with an affine scaling of its clock, for
instance to represent it on a normalized interval [0, 1].

Everything is exact in Col. We work on *open* time sets with tiny collars
enough to glue. We intend knots separated by at least the collar width.
-/

@[expose] public noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric
open scoped Matrix

variable [Scale]

/-- The incident field `H`, interaction clock `μ`, and strength `τ` are
given. `C` is the coarse budget, `T` the exterior time width. -/
structure Scene (S : Set 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (μ τ : 𝓡 → 𝓡)
    (C T : ℝ) (f : 𝓡 → Raw) : Prop where
  isOpen : IsOpen S
  large : 1 ≤ C
  reg : RegularOn (Function.uncurry f) (S ×ˢ univ)
  confined : Raw.Confined S f
  jet : ∀ t ∈ S, ∀ x, JetBound (closedBall 0 C⁻¹) (Function.uncurry f) (t, x) C
  safe : ∀ t ∈ S, ∀ x, (f t).a x ≠ 0 → C⁻¹ ≤ ‖(f t).W x‖
  div : ∀ t ∈ S, ∀ x, cdiv univ (f t).ω x = 0
  shader : ∀ t ∈ S, Raw.Shader (H t) (μ t) (τ t) t f
  far : ∀ t ∈ S, ∀ x, 1 < ‖x‖ → JetBound (closedBall 0 T) (fun s => (f s).b x) t C

/-!
## Passive tag fields

A single pair of auxiliary tags suffices to track ambient stability
through the folds and tip stretches. Initialize `q(x)=(A(x),A(x)x)`
for a cutoff A around the vorticity. Transport; at seams retain
a first-integral certificate giving a nondegenerate triple of label
covectors whenever the scalar tag has appreciable size. In particular
this gives stability along all paths with nonvanishing vorticity.

These tags concern the base motion only, i.e. strength zero.
-/

/-- A scalar and displacement set, used to store labels. -/
abbrev Tag := AsymptoticVector3 → 𝓡 × AsymptoticVector3

/-- Homogenized label covectors. -/
def covectors (q : Tag) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ (fun y => (q x).1 • (q y).2 - (q y).1 • (q x).2) x

structure Marked (f : Raw) (q : Tag) : Prop where
  on_vort (x) : f.ω x ≠ 0 → (q x).1 = 1
  det (x) : (covectors q x).det = (q x).1 ^ 6

/-- Auxiliary tags transported by a velocity `v`. -/
structure Ribbon (S : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (C : ℝ) (q : 𝓡 → Tag) : Prop where
  isOpen : IsOpen S
  large : 1 ≤ C
  reg : RegularOn (Function.uncurry q) (S ×ˢ univ)
  confined : ∀ t ∈ S, Function.support (q t) ⊆ closedBall 0 1
  jet : ∀ t ∈ S, ∀ x, JetBound (closedBall 0 C⁻¹) (Function.uncurry q) (t, x) C
  transported : ∀ t ∈ S, ∀ x, dirDerivWithin univ (1, v t x) (Function.uncurry q) (t, x) = 0

/-!
## Parameterized packing solutions
-/

/-- A family of packing scenes analytic in stress strength.

To assemble through packing, it's enough to provide a Reel (cost
`budget`, or `deep` during deep winding) and sharp pointwise exterior
velocity bounds. We deduce:

* regular dependence including stress strength on a smaller domain;
* mixed spacetime and parameter jets at the cost scale;
* sharper mixed spacetime jets for exterior velocity and variation.
-/
structure Reel (I : Set 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (γ : 𝓡 → 𝓡)
    (C : ℝ) (L : Vortex) : Prop where
  large : 1 ≤ C
  command : Command I H
  scene : ∀ σ : 𝓡, ‖σ‖ < C⁻¹ →
    Scene I H (fun _ => 1) (fun t => σ * γ t) C sight (fun t => L (t, σ))
  disc : ∀ t ∈ I, ∀ x, ∀ a : 𝓡, ‖a‖ < C⁻¹ →
    Disc (fun z => L (t, a * z) x)

/-!
## Results of packing stages

This is the layer interface going from the packing stages (DA, Tip,
RT) into two-way matching, Guard and material flow.
Use at the common scope width (`Slot.tiny` in stress). Each stage
has its own fixed incident field (command), harmonic and globally
regular including during excursions, and its own internal derivative
cost. We're also interested in the analytic dependence of both
exterior fields (`Glow`) as the trial varies.
-/

variable [Params]

/-- Packing result on an open time interval. -/
structure Harvest (I : Set 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (γ : 𝓡 → 𝓡)
    (C A : ℝ) (L : Vortex) : Prop where
  isOpen : IsOpen I
  command : Command I H
  evolving : L.Evolving (scope I) (fun p => H p.1) (fun p => p.2 * γ p.1)
  price : ∀ p ∈ scope I, L.Price C 1 p
  confined : ∀ p ∈ scope I, Function.support (L p) ⊆ closedBall 0 1
  far : Exterior I A (fun t => L.b (t, 0))
  far1 : Exterior I variationCost L.b1

/-- A packing result with ambient control through the entire workspace,
not just in the material set. `r` is the radius beyond which there's no
radial drift (in sharp norm). Typically `1`. -/
structure Ambient (I : Set 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (γ : 𝓡 → 𝓡)
    (C A r : ℝ) (L : Vortex) : Prop extends Harvest I H γ C A L where
  room : Room (L.current H) H I workspace r C

end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
