module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Section area -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} (g : Lor M) (U : Set M)

/-- Smooth spacelike Cauchy hypersurface. -/
structure Slice (S : Set M) : Prop where
  cauchy : g.Cauchy U S
  regular : ∀ x ∈ S, ∃ f : M → ℝ, CdAt M line ∞ f x ∧ g.TemporalAt f x ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0

/-- Cauchy slices exist arbitrarily far to the future. -/
def Cofinal : Prop := ∀ K ⊆ U, IsCompact K → ∃ S, Slice g U S ∧ K ⊆ g.chronPast U S

namespace Exact
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix
variable {n : ℕ}

/-- Normalized Euclidean Hausdorff 2-measure in coordinates. -/
def euclidean (n : ℕ) : Measure (V n) :=
  Measure.map WithLp.ofLp (μHE[2] : Measure (EuclideanSpace ℝ (Fin n)))

/-- Squared Euclidean length. -/
def quad (x : V n) : ℝ := x ⬝ᵥ x

/-- Squared length in the frozen metric at x, in that point's preferred chart. -/
def chord (g : Lor M) (x y z : M) : ℝ :=
  let v := M.chart x y - M.chart x z
  bil (g.mat x) v v

/-- Contractive parametrization: continuous on D and nonexpansive on sufficiently
nearby secants (at each point, using that point's preferred chart and frozen metric).
We will only need this restricted to maps landing in a smooth spacelike slice. -/
structure Short (g : Lor M) (f : V n → M) (D : Set (V n)) : Prop where
  cont : ContinuousOn f D
  bound : ∀ x ∈ D, ∀ᶠ p in 𝓝 (x, x), p.1 ∈ D → p.2 ∈ D →
    chord g (f x) (f p.1) (f p.2) ≤ quad (p.1 - p.2)

/-- Cost to cover by one short parametrization. -/
def cost (g : Lor M) (A : Set M) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ D : Set (V n), ⨅ f : V n → M,
    ⨅ (_ : Short g f D) (_ : A ⊆ f '' D), euclidean n D

/-- Area = normalized Riemannian Hausdorff 2-measure (evaluated only on subsets of a
smooth spacelike slice). Convention: Carathéodory construction by short parametrizations.
Concretely, cover by countably many images of subsets of Euclidean spaces; pay their sum
of Hausdorff areas; take the infimum. -/
def area (g : Lor M) : OuterMeasure M :=
  OuterMeasure.boundedBy (cost g)

/-- Inverse stereographic parametrization. -/
abbrev angle (b : Bool) : V 2 → sph 2 := (sph.stereo b).symm

/-- Points of the parameter domain where this chart is preferred. -/
def sector (b : Bool) : Set (V 2) := {v | sph.side (angle b v) = b}

variable (k : sph 2 → Mat 2 2)

/-- Area density in sector b. -/
def weight (b : Bool) (v : V 2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (k (angle b v)).det)

/-- Area of the cut metric: the ordinary area integral, using each point's preferred
stereographic patch (closed upper hemisphere and open lower hemisphere). -/
def cutArea : ℝ≥0∞ :=
  ∑ b : Bool, ∫⁻ v in sector b, weight k b v

end Exact

open Exact in
/-- Finite area on every section and uniform area divergence late.
In particular, divergence along every smooth Cauchy temporal foliation. -/
structure Growth (E : Set M) : Prop where
  finite : ∀ S, Slice g U S → area g (S ∩ E) < ⊤
  late : ∀ N : ℝ, ∃ K ⊆ U, IsCompact K ∧
    ∀ S, Slice g U S → K ⊆ g.chronPast U S → ENNReal.ofReal N ≤ area g (S ∩ E)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
