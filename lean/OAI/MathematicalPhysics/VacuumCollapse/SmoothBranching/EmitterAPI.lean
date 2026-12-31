module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords

/-!
# Chamber I: emitter and observer theorem interface
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace Emitter

open Filter Topology Set

variable {N : Mfd 4}

/-- Kretschmann peak and (for A and the reflecting case) strict winding on
the limiting ray. -/
structure Station.Curvature {p : Profile} (s : Station p) (winding : Bool) : Prop where
  peak : ∃ t ∈ uIcc 0 p.P, Coord.K s.g (s.pos t) ≠ 0
  winds : winding → StationWinds (Coord.K s.g ∘ s.pos) (Coord.P s.g ∘ s.pos) p.P

/-- Engine input, chamber I: seam convergence and limiting station tests. -/
def EngineI (p : Profile) (g : MatField) (winding : Bool) : Prop :=
  ∃ s : Station p, Good p s g ∧ s.Curvature winding

/-- The geometry of I is realized in the ambient region. We only need the tail.
The metric is given in an actual chart and agrees on a neighborhood of the closed
spatial domain (so we don't have to reason about derivatives at the rim). -/
structure Realizes (p : Profile) (e : OpenPartialHomeomorph N (V 4))
    (G : Lor N) (U : Set N) (g : MatField) : Prop where
  regular : G.Regular 2 U
  chart : IsChart N 3 e
  cylinder : ∀ᶠ t in atTop, ∀ x ∈ p.D,
    tx t x ∈ e.target ∧ e.symm (tx t x) ∈ U ∧
    (G.inChart e).cone =ᶠ[𝓝 (tx t x)] fun y => Cone.ofSlice (g y)
  sliced : ∀ᶠ t in atTop, ∀ x ∈ p.D, Sliced (g (tx t x))

/-- Approach to the tip (singularity) of I. -/
def Tip (p : Profile) (e : OpenPartialHomeomorph N (V 4)) (γ : ℝ → N)
    (l : Filter ℝ) : Prop :=
  (∀ᶠ t in l, γ t ∈ e.source ∧ sp (e (γ t)) ∈ p.D) ∧
  Tendsto (fun t => e (γ t) 0) l atTop

/-- Approach data on the seam. -/
def Samples (p : Profile) (e : OpenPartialHomeomorph N (V 4))
    (γ : ℝ → Tangent N) : Prop :=
  ∃ (s : ℕ → ℝ) (x : ℕ → V 3), Tendsto s atTop (𝓝[<] 0) ∧
    Tendsto (fun n => Real.log (-s n) / p.a n) atTop (𝓝 (-p.d)) ∧
    Tendsto x atTop (𝓝 p.x) ∧
    ∀ᶠ n in atTop, x n ∈ p.D ∧ (γ (s n)).base = e.symm (tx (p.a n) (x n))

/-- Conclusions for global use (Ih1, Gd1, Ap). -/
structure Facts (p : Profile) (e : OpenPartialHomeomorph N (V 4))
    (G : Lor N) (U : Set N) (winding : Bool) : Prop where
  period : 0 < p.P
  d_pos : 0 < p.d
  /-- The two emitters and their approach rate on the seam. -/
  emit (massive : Bool) :
    ∃ (a : ℝ) (γ : ℝ → Tangent N), G.IsEmitter U winding massive a γ ∧
      Tip p e (fun t => (γ t).base) (𝓝[<] 0) ∧
      Samples p e γ
  /-- All causal geodesics going to the tip have finite remaining parameter. -/
  finite : ∀ (I : Set ℝ) (γ : ℝ → Tangent N),
    IsOpen I → I.OrdConnected → G.GeoOn γ I → (∀ t ∈ I, G.IsCausal (γ t)) →
    (∀ t ∈ I, (γ t).vec ≠ 0) →
    Tip p e (fun t => (γ t).base) (upperEnd I) → BddAbove I
  /-- Phase-measure estimate in transverse form: timelike geodesics going to the
  tip must hit an exceptional set null in dimension six (observer data dimension). -/
  avoid (hr : Reg N 2) :
    ∃ S : Set (Tangent N), (N.TM hr).Null 6 S ∧ ∀ (I : Set ℝ) (γ : ℝ → Tangent N),
      I.Nonempty → IsOpen I → I.OrdConnected → G.GeoOn γ I →
      (∀ t ∈ I, G.UnitTime (γ t)) →
      Tip p e (fun t => (γ t).base) (upperEnd I) → ∃ᶠ t in upperEnd I, γ t ∈ S

class API : Prop where
  facts {p : Profile} {M : Mfd 4} {e : OpenPartialHomeomorph M (V 4)} {G : Lor M} {U : Set M}
    {g : MatField} {winding : Bool} :
    EngineI p g winding → Realizes p e G U g → Facts p e G U winding

namespace EngineI
export API (facts)
end EngineI

end Emitter
end

/-! ## Run parameters -/

open Filter

/-- Red seam point and limiting affine decay exponent. -/
class EmitterStart where
  x : V 3
  d : ℝ

def EmitterStart.onPeriod [EmitterStart] (P : ℝ) : Emitter.Profile :=
  ⟨World.disk, P, EmitterStart.x, EmitterStart.d⟩

def EmitterStart.profile [Chambers] [EmitterStart] : Emitter.Profile :=
  EmitterStart.onPeriod Chambers.period

/-- Chamber I input to Emitter theorem on each launch (for sufficiently late launches).
The convergence here is window-by-window along an individual launch (no uniformity across
launches required). -/
class EmitterGO (wind : Bool) [Chambers] [EmitterStart] : Prop where
  engine : ∀ᶠ n in atTop, Emitter.EngineI EmitterStart.profile (Chambers.gi n) wind

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
