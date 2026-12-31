module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Core
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dark field conventions

For Hj, Xn1. We will use local arguments involving a few finite null
segments and probe deformations. The corresponding hypotheses on
fields are phrased here as properties on open sets, using distribution
germs. No echo laws, end behavior or support conditions here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology
open Ultra Generic Distr EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Chamber equations -/

def scale (x : V 4) : ℝ := Real.exp (-2 * x 0)

def scaled (w : V 4 → Ten ℝ) (x : V 4) : Ten ℝ := scale x • w x

def phys (g : Bichar.Met) : V 4 → Ten ℝ := scaled (fun x => ten (g x))

/-- Lie variation as chamber metric variation. -/
def gauge (g : Bichar.Met) (X : V 4 → V 4) (x : V 4) : Ten ℝ :=
  (scale x)⁻¹ • lie (WJ.j1 (phys g) x) (WJ.j1 X x)

def qdot (g : Bichar.Met) (X : V 4 → V 4) (z : Sky) : ℝ :=
  z.cov g ⬝ᵥ X z.1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (g : Bichar.Met) (y : Sky → E) (z : Sky) : E :=
  fderiv ℝ y z (z.rayGen g)

def euler (y : Sky → E) (z : Sky) : E :=
  fderiv ℝ y z (0, z.2)
end

/-- A chamber metric, its variation, and optical variation. The latter two may
be distributions. We do not include a domain of validity. -/
structure Shade where
  g : Bichar.Met
  w : Sq (V 4 → Ten ℝ)
  y : Sq (Sky → ℝ)

namespace Shade

structure Vacuum (a : Shade) (x : V 4) : Prop where
  sm : Sm a.g x
  sliced : ∀ᶠ t in 𝓝 x, Sliced (a.g t)
  zero : ∀ᶠ t in 𝓝 x, ein 0 (WJ.j2 (phys a.g) t) = 0
  weak_w : Weak a.w x
  linear : (fun t =>
    fderiv ℝ (ein 0) (WJ.j2 (phys a.g) t) (WJ.j2 (scaled a.w) t)) =ᵈ[x] 0

/-- Einstein and linearized transport equations near this phase point. -/
structure Good (a : Shade) (z : Sky) : Prop where
  vacuum : a.Vacuum z.1
  ne : z.2 ≠ 0
  weak_y : Weak a.y z
  euler : Beat.euler a.y =ᵈ[z] a.y
  transport : along a.g a.y =ᵈ[z] (fun t => -(Sky.src a.g t ⬝ᵥ a.w t.1))

/-- The sky-Hessian tests vanish in this patch. No global uniqueness. -/
structure Dark (a : Shade) (z : Sky) : Prop where
  smooth : Smooth a.y z
  dark : ∀ᶠ t in 𝓝 z, DarkAt a.g (value a.y) t

/-- The representative can be used for wavefront-restricted pullback on
momentum graphs and other transversals. -/
def Clear (a : Shade) (z : Sky) : Prop :=
  ∀ᶠ t in 𝓝 z, ∀ ξ : Sky →L[ℝ] ℝ, ξ ≠ 0 →
    (¬ ∃ k : V 4, bil (a.g t.1)⁻¹ k k = 0 ∧ ∀ s : Sky, ξ s = k ⬝ᵥ s.1) → RF a.y t ξ

end Shade

/-! ## Grid bounds -/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All spacetime jets of normalized differences bounded by powers of K. -/
def Soft (u : Hy (Grid (E → F))) (x : E) : Prop :=
  ∀ s ⊆ Grid.axes, ∀ b c, CB poly (Grid.coef s b c u) x 1

/-- Normalized differences bounded by powers of K, in distributions. -/
def Mild [MeasureTheory.MeasureSpace E] (u : Hy (Grid (Sq (E → F)))) (x : E) : Prop :=
  ∀ s ⊆ Grid.axes, ∀ b c, DB poly (Grid.coef s b c (fun i j => u i j)) x 1
end

def Nearby {E : Type} [TopologicalSpace E] (x : E) (P : Hy (E → Prop)) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ t ∈ s, P t)

structure Fine (γ : Hy (Grid Shade)) (z : Sky) : Prop where
  good : Nearby z (fun t => ∀ i j, (γ i j).Good t)
  soft : Soft (fun i j => (γ i j).g) z.1
  mild_w : Mild (fun i j => (γ i j).w) z.1
  mild_y : Mild (fun i j => (γ i j).y) z

/-! ## Remote test -/

def flow (g : Bichar.Met) (s : ℝ) (z : Sky) : Sky :=
  z.atTime g (z.t + s)

def yBeat [UIdx] (γ : Grid Shade) [Distr.RIdx] (z : Sky) : ℂ :=
  Grid.beat (fun i j => ((γ i j).y z : ℂ))

/-- At the cut a fixed time displacement s from the interaction event,
mixed-coefficient data have negligible test against the beat phase.
Phase ψ takes the positive-exponent sign, so we demodulate with a minus. -/
def Fades (g : Bichar.Met) (γ : Hy (Grid Shade)) (z : Sky) (s : ℝ) (ψ : V 4 → ℝ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ a : Sky → ℂ, Test a U →
    ‖pair (fun t => osc (K * ψ t.1) * yBeat γ (flow g s t))
          (fun t => ContinuousLinearMap.mul ℝ ℂ (a t))‖ ≺ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
