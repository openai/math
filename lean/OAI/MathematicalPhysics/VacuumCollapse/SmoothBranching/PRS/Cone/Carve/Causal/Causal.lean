module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity

/-!
# A causal physical solver with permanent weight

On the punctured cylinder we want low-frequency range statements, allowing
gas; cf. PRS I.G (inner cap). For one of the limiting problems we prove them
by a forward/backward Cauchy solution from the equatorial launch section.
See also PRS I.F. Here we can use the **whole** cylinder and both null cones:
with the permanent weight we can solve from the puncture.

Notation as in Render; in particular the Einstein and stress operators
already include normalizations. The physical perturbation is `power a • h`
(WITH the weight); `h` itself and the target similarly stripped of their weights
are bounded. The launch brightness is held fixed.

The theorem `solve` has no family uniformity requirements. Its threshold for
the weight is independent of the (possibly huge) constants in the smoothing
hypothesis. The background pair (`g`, `U`) will solve the gas-gravity system;
we only ask for its consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Cyl Render Render.Gas Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

def power (a : ℝ) (x : V 4) : ℝ := Real.exp (a * ell x)

def TimeLike (g : Tensor) : Prop :=
  ∃ K, IsCompact K ∧ (∀ z ∈ K, Sliced (EAlg.mat z)) ∧ (∀ x, x ≠ 0 → g x ∈ K)

/-- Properties needed of the metric part of the linearized gas response
at one weight. Stress and brightness outputs here are already divided by the
weight. Input brightness variation at launch is zero. -/
structure Matter (j : ℕ) (g : Tensor) (U : Light) (a : ℝ)
    (T : Tensor → Tensor) : Prop where
  add : ∀ h h', (cdGauge 20).mem h → (cdGauge 20).mem h' →
    T (h + h') = T h + T h'
  ward : ∀ h, (cdGauge 20).mem h →
    divert g (gravLin g (power a • h) - power a • T h) = 0
  sky : ∀ k, 20 ≤ k → k ≤ 10*j → ∀ h, (cdGauge k).mem h →
    ∃ B : Light, (phaseGauge 2 1).mem B ∧ IsPhase 2 ↑(k-5) B ∧
      (∀ y, B (tx 0 y) = 0) ∧
      (∀ x p, x ≠ 0 → p ≠ 0 →
        transport (met g) (power a • B) x p = dForceLight g U (power a • h) x p) ∧
      power a • T h = dStressOf g U (power a • h) (power a • B)
  gain : ∀ s : ℕ, j ≤ s → s ≤ 10*j →
    ((loc (sob (s+1))).op (loc (sob (s + 1/1000)))).mem T

class API : Prop where
  solve {j : ℕ} {g : Tensor} {U : Light} :
    200 ≤ j → TimeLike g → (cdGauge (10*j)).mem g → (phaseGauge 2 (10*j)).mem U →
    ∀ᶠ a in atTop, ∀ T, Matter j g U a T →
      ∀ F, (cdGauge (10*j)).mem F → divert g (power a • F) = 0 →
        ∃ h, (cdGauge j).mem h ∧ gravLin g (power a • h) - power a • T h = power a • F
  /-- Repeat with twist for vacuum (especially the Minkowski limiting profile). -/
  twist {j : ℕ} {g : Tensor} :
    200 ≤ j → TimeLike g → (cdGauge (10*j)).mem g → grav g = 0 →
    ∀ᶠ a in atTop, ∀ (p : ℕ) (z : Circle), Echo p g →
      ∀ F : Fin 2 → Tensor, Twists p z F → (∀ i, (cdGauge (10*j)).mem (F i)) →
        (∀ i, divert g (power a • F i) = 0) →
          ∃ h : Fin 2 → Tensor, Twists p z h ∧ (∀ i, (cdGauge j).mem (h i)) ∧
            ∀ i, gravLin g (power a • h i) = power a • F i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
