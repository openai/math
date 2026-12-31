module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A profile-emitter test

Work in chamber I, the singular side of the fold. In addition to
the emitter and its collapse test we record a **sharp** relation
between its own proper (or affine) time and chamber calendar.
The Kretschmann scalar has an asymptotic log-periodic profile in
that time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

open SmoothBranching.World

/-- Which reading to use. -/
def polarity : Option Bool → ℝ → ℝ
  | none, k => |k|
  | some true, k => k
  | some false, k => -k

structure Carrier where
  a : ℝ
  γ : ℝ → Tangent (flat 4)

namespace Carrier
variable (x : Carrier)

def base (s : ℝ) := (x.γ s).base

def time (s : ℝ) : ℝ := x.base s 0

def k (g : Lor (flat 4)) (s : ℝ) := g.kretsch (x.base s)

structure Good (g : Lor (flat 4)) (ρ T d : ℝ) (massive : Bool) : Prop where
  emitter : g.IsEmitter (interior iCoords) false massive x.a x.γ
  sharp : ∃ C : ℝ, ∀ᶠ s in 𝓝[<] 0, |Real.log (-s) + d * x.time s| ≤ C
  early : ∀ b, b < 0 → ∃ C : ℝ, ∀ s ∈ Ioc x.a b, |x.k g s| ≤ C
  tip : Tendsto x.time (𝓝[<] 0) atTop
  profile : ∃ F : ℝ → ℝ, Continuous F ∧ Function.Periodic F (d * T) ∧
    (∃ v, 0 < F v) ∧ (∃ v, F v < 0) ∧
    Tendsto (fun s => (-s) ^ (4 * ρ / d) * x.k g s - F (-Real.log (-s))) (𝓝[<] 0) (𝓝 0)

/-- First reading, well-defined for large levels. -/
def mark (g : Lor (flat 4)) (σ : Option Bool) (Y : ℝ) : ℝ :=
  sInf {s ∈ Ioo x.a 0 | polarity σ (x.k g s) = Y}
class LevelAPI : Prop where
  levels {x : Carrier} {g : Lor (flat 4)} {ρ T d} {massive}
    (h : x.Good g ρ T d massive) (hg : g.Regular 2 (interior iCoords))
    (hr : 0 < ρ) (ht : 0 < T) (hd : 0 < d) (σ : Option Bool) :
    Tendsto (x.mark g σ) atTop (𝓝[<] 0) ∧ ∃ C : ℝ, ∀ᶠ Y in atTop,
      IsLeast {s ∈ Ioo x.a 0 | polarity σ (x.k g s) = Y} (x.mark g σ Y) ∧
      |4 * ρ * x.time (x.mark g σ Y) - Real.log Y| ≤ C

export LevelAPI (levels)

end Carrier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
