module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Metric readout in one chart and line-law conclusions

The output slot will have order −1. In the application, use a windowed
slot (the analytic hypotheses concern diagonal principal symbols),
reading on a smaller patch where the window is strictly positive; the
decoding map can divide it out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type}

/-- Real slot output as function on spacetime. -/
def slot (S : Slot I J) (u : ℝ → FSeq 3 I) (z : X) (j : J) : ℝ :=
  (S.read (z 0) (u (z 0)) (sp z) j).re

/-- Smooth readout of the metric from slot `S` on patch U. -/
def Reads [Fintype J] (U : Set (V 3)) (S : Hy (Slot I J)) (u : Hy (ℝ → FSeq 3 I))
    (g : G) (a : Hy G) : Prop :=
  ∃ f : X × (J → ℝ) → Mat 4 4,
    (∀ z ∈ plank U, ContDiffAt ℝ ∞ f (z, 0) ∧ g z = f (z, 0)) ∧
    Ev (∀ z ∈ plank U, a z = f (z, slot S u z))

/-- Conclusions in one patch for the approximating metrics: short-line laws
and scale control by envelopes with bounded moments. -/
structure Report [Freq] (U : Set (V 3)) (g : G) (a : Hy G) : Prop where
  close {z : Hy X} : Halo U z → ‖a z - g z‖ ≺ₛ 1
  law : Kernel.Law U g a
  envelope {K : Set (V 3)} (compact : IsCompact K) (sub : K ⊆ U) :
    ∃ w : Hy (X → ℝ), Ev (Envelope (plank K) Freq.N⁻¹ (a - g) w) ∧
      ∀ m : ℕ, (∫ x in plank K, |w x| ^ (2 * m)) ≲ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
