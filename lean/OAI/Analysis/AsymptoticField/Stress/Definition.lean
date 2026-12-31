module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Nearly-internal Euler with string tension: snapshots and evolution

See Paper II, in particular `RT.r1` (physical force). Raw interface
useful for e.g. joining spool trajectories to the root motion. Works
purely with physical fields, forgetting all moving charts, frame
variables, command synthesis, parcel labels etc.

Treat the stress nonlinearly with a possibly tiny multiplier `τ`,
so first-variation equations can be recovered by differentiation.
We also provide a separate interaction clock `μ`: e.g. change its sign
and that of the prescribed incident field to solve backwards.
-/

open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Stress

open Set Metric
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Eulerian fields at one time:
vorticity, material tangent, material square-root weight. Physical space. -/
abbrev Raw := AsymptoticVector3 → AsymptoticVector3 × AsymptoticVector3 × 𝓡

namespace Raw

def ω (f : Raw) (x : AsymptoticVector3) : AsymptoticVector3 := (f x).1
def W (f : Raw) (x : AsymptoticVector3) : AsymptoticVector3 := (f x).2.1
def a (f : Raw) (x : AsymptoticVector3) : 𝓡 := (f x).2.2

/-- Induced velocity. -/
def b (f : Raw) : AsymptoticVector3 → AsymptoticVector3 := NearlyInternal.cBs f.ω

/-- Total velocity at given incident field and clock. -/
def vel (f : Raw) (v : AsymptoticVector3 → AsymptoticVector3)
    (μ : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  v x + μ • f.b x

/-- Unit direction (used only on support of the stress). -/
def dir (w : AsymptoticVector3) : AsymptoticVector3 := (csqrt (w ⬝ᵥ w))⁻¹ • w

/-- String curvature force (before tension multiplier). -/
def force (f : Raw) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ((f.a x) ^ 2) • dirDerivWithin univ (f.W x) (fun y => dir (f.W y)) x

/-- Evolution at time `t`. The incident field `v`, interaction clock
`μ` and tension `τ` are given here only for this time.
Does not include regularity (intended: spacetime `RegularOn` on open sets). -/
structure Shader (v : AsymptoticVector3 → AsymptoticVector3) (μ τ t : 𝓡) (f : 𝓡 → Raw) : Prop where
  vort (x) :
    dirDerivWithin univ 1 (fun s => (f s).ω x) t =
    ccurl univ
      (fun y => ((f t).vel v μ y ⨯₃ (f t).ω y) + (μ * τ) • (f t).force y) x
  tangent (x) :
    dirDerivWithin univ 1 (fun s => (f s).W x) t =
    dirDerivWithin univ ((f t).W x) ((f t).vel v μ) x -
      dirDerivWithin univ ((f t).vel v μ x) (f t).W x
  weight (x) :
    dirDerivWithin univ 1 (fun s => (f s).a x) t =
    -dirDerivWithin univ ((f t).vel v μ x) (f t).a x

/-- Slice bounds at some (possibly very large) scale `C`.
No time derivatives. -/
structure Window (C : ℝ) (f : Raw) : Prop where
  large : 1 ≤ C
  reg : Regular f
  jetNorm (x) : JetBound (closedBall 0 C⁻¹) f x C
  support : Function.support f ⊆ closedBall 0 C
  safe (x) : f.a x ≠ 0 → C⁻¹ ≤ ‖f.W x‖
  div (x) : cdiv univ f.ω x = 0

/-- Solution on a time set `S`, intended open. -/
structure Picture (S : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (μ τ : 𝓡 → 𝓡)
    (C : ℝ) (f : 𝓡 → Raw) : Prop where
  reg : RegularOn (Function.uncurry f) (S ×ˢ univ)
  window (t) : t ∈ S → Window C (f t)
  eqn (t) : t ∈ S → Shader (v t) (μ t) (τ t) t f

/-- Stronger support condition used in the winding apparatus. -/
def Confined (S : Set 𝓡) (f : 𝓡 → Raw) : Prop :=
  ∀ t ∈ S, Function.support (f t) ⊆ closedBall 0 1

/-- Deformation bound in the small curl uniqueness criterion.
Regular subflows on a ball containing all the vorticity. -/
def Tight (S : Set 𝓡) (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (D : ℝ) : Prop :=
  ∀ base ∈ S, ∃ r > (1 : ℝ), ∃ X : 𝓡 → AsymptoticVector3 → AsymptoticVector3,
    RegularOn (Function.uncurry X) (S ×ˢ ball 0 r) ∧
    ∀ x : AsymptoticVector3, ‖x‖ < r → X base x = x ∧
    ∀ t ∈ S, dirDerivWithin univ 1 (fun s => X s x) t = u t (X t x) ∧
      max 1 ‖X t x‖ = max 1 ‖x‖ ∧
      (jacobianWithin univ (X t) x).det = 1 ∧ ‖jacobianWithin univ (X t) x‖ ≤ D

/-- Velocity associated with a (time-dependent) vorticity,
incident field and interaction clock. -/
def field (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (μ : 𝓡 → 𝓡) (Ω : 𝓡 →
    AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  v t x + μ t • NearlyInternal.cBs (Ω t) x

/-- Unstressed vorticity evolution, no other data. -/
structure Vort (S : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (μ : 𝓡 → 𝓡)
    (Ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn (Function.uncurry Ω) (S ×ˢ univ)
  support : ∀ t ∈ S, Function.support (Ω t) ⊆ closedBall 0 1
  div : ∀ t ∈ S, ∀ x, cdiv univ (Ω t) x = 0
  vort : ∀ t ∈ S, ∀ x,
    dirDerivWithin univ 1 (fun s => Ω s x) t =
    ccurl univ (fun y => field v μ Ω t y ⨯₃ Ω t y) x

end Raw

end Stress

end

end OAI.Analysis.AsymptoticField
