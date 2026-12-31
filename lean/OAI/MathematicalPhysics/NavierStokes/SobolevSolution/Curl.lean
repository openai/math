module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Bridges to differential equations

Here we state intrinsic properties of our solutions defined by integral
equations (see `Unforced` for proofs).

## Vorticity formulation for Paper I

`CurlSolves` spells out the solution notion in Paper I under
"What survives a reversed motion?" (also allowing a real
coefficient `c` on self-advection), here for drifts continuous
into `H⁴` (in particular covers smooth compactly supported drifts).
The equation for vorticity is an equality in `H⁰` (L²); in particular
spatial derivatives there are Sobolev derivatives. The Sobolev
time derivative and curl equation include one-sided derivatives
at the endpoints.

`CurlBridge` states the equivalence with the Sobolev mild equation
for divergence-free data and prescribed divergence-free drift.

## Meaning of unforced solution and lifespan

Here we spell out what the strong solution and lifespan in the
results of Paper V deliver, without even referring to an integral
equation. See `UnforcedBridge`. The solution is classical after
time zero (including time zero if the data have all orders, e.g.,
are smooth of compact support). It is unique and maximal in
the vorticity class of `CurlSolves` with zero drift.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace SobolevSolution
open scoped FastVector FastLp FastSob ContDiff
open Set

local notation "H₃" => Sobolev 3 R3
local notation "H₂" => Sobolev 2 R3

/-- Strong solution of the vorticity formulation. -/
structure CurlSolves (ν c : ℝ) (h : ℝ → R3 → R3) (f : H₃) (T : ℝ) (u : ℝ → H₃) : Prop where
  init : u 0 = f
  continuous : ContinuousOn u (Icc 0 T)
  c1 : ContDiffOn ℝ 1 (fun t => HartleySpace.toWeight (.polynomial 1) (u t)) (Icc 0 T)
  div : ∀ t ∈ Icc 0 T, ∀ x, coordDivergence (u t) x = 0
  equation :
    let vort : ℝ → H₂ := fun t => HartleySpace.curl (.polynomial 2) (u t)
    ∀ t ∈ Icc 0 T, (∀ x, vort t x = curl (u t) x) ∧
      ∃ B : H₂, (∀ x, B x = cross (c • u t x + h t x) (vort t x)) ∧
        HasDerivWithinAt (fun s => HartleySpace.toWeight (.polynomial 0) (vort s))
          (HartleySpace.curl (.polynomial 0) B + ν • HartleySpace.coordLaplacian
            (.polynomial 0) (vort t)) (Icc 0 T) t

/-- Equivalence to the mild equation, for a nontrivial time interval. -/
def CurlBridge : Prop :=
  ∀ {ν c : ℝ}, 0 < ν →
    ∀ {h : ℝ → R3 → R3}, IsDrift (.polynomial 3) h → (∀ t, Solenoidal (h t)) →
      ∀ {f : H₃}, Solenoidal f → ∀ {T : ℝ}, 0 < T → ∀ {u : ℝ → H₃},
        (CurlSolves ν c h f T u ↔ SolvesWithDrift ν c h f T u)

/-- Belongs to every (high) Sobolev space. -/
def AllOrders {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : R3 → E) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ g : Sobolev k E, (g : R3 → E) = f

/-- Classical equations. `p` is the pressure when c=1;
in general use c times p for the pressure. -/
structure ClassicalOn (ν c : ℝ) (s : Set ℝ) (u : ℝ → R3 → R3)
    (p : ℝ → R3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (s ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ (Function.uncurry p) (s ×ˢ univ)
  div : ∀ t ∈ s, ∀ x, coordDivergence (u t) x = 0
  equation : ∀ t ∈ s, ∀ x, HasDerivWithinAt (fun r => u r x)
    (ν • coordLaplacian (u t) x - c • (advect (u t) (u t) x + grad (p t) x)) s t

/-- Canonical pressure via projection (to be multiplied by `c` as above). -/
def pressure {k : ℕ} (f : Sobolev k R3) : Sobolev k ℝ :=
  HartleySpace.pressure (HartleySpace.outer f f)

/-- Characterization of solution and lifespan. -/
structure IsMaximal {k : ℕ} (ν c : ℝ) (f : Sobolev k R3) (L : EReal)
    (u : ℝ → Sobolev k R3) : Prop where
  positive : 0 < L
  init : u 0 = f
  continuous {T : ℝ} (hT : (T : EReal) < L) : ContinuousOn u (Icc 0 T)
  classical {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : (b : EReal) < L)
    (hs : 0 < a ∨ AllOrders f) :
    ClassicalOn ν c (Icc a b) (fun t => u t) (fun t => pressure (u t))
  solves {T : ℝ} (hT : 0 < T) (hL : (T : EReal) < L) :
    CurlSolves ν c 0 (HartleySpace.toWeight (.polynomial 3) f) T
      (fun t => HartleySpace.toWeight (.polynomial 3) (u t))
  maximal {T : ℝ} (hT : 0 < T) {v}
    (hv : CurlSolves ν c 0 (HartleySpace.toWeight (.polynomial 3) f) T v) :
    (T : EReal) < L ∧ ∀ t ∈ Icc 0 T, ∀ x, v t x = u t x

/-- Maximality of `SobolevSolution.solution` (together with `SobolevSolution.lifespan`). -/
def UnforcedBridge : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {ν : ℝ}, 0 < ν → ∀ (c : ℝ) {f : Sobolev k R3}, Solenoidal f →
    IsMaximal ν c f (lifespan ν c f) (solution ν c f)

/-! ## Space transformations -/

/-- The linear change of velocity, length scale, and center,
`rescale a s b f (x) = a f(s x + b)` when s > 0 and k ≥ 2. -/
def rescale {k : ℕ} (a s : ℝ) (b : R3) : Sobolev k R3 →L[ℝ] Sobolev k R3 :=
  a • (HartleySpace.dilate s).comp (HartleySpace.translate b)

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes
