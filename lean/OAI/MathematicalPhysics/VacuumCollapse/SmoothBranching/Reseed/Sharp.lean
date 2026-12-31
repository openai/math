module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm

/-!
# Sharp Sobolev patch

Refinement of the supported constraint solver, for gluing almost-matching
vacuum data on bounded Euclidean patches. Besides tame estimates, an
estimate without derivative loss relative to a reference datum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ADS ADS.Patch Set MeasureTheory

open Constraint
open ENNReal (ofReal)
open scoped Matrix.Norms.Elementwise

/-- Squared spatial Sobolev norm; same as `energy`. -/
abbrev sobSq (j : ℕ) (U : Set (V 3)) (d : Data) : ENNReal :=
  (∫⁻ x in U, WideNorm.energy j d.h x) +
  ∫⁻ x in U, WideNorm.energy (j-1) d.k x

class Sharp : Prop where
  patch {D U : Set (V 3)} {S : Submodule ℝ Source} :
    Region D → IsOpen U → D ⊆ U → Detects 0 Data.euclidean D S →
    ∃ δ > 0, ∃ corr, Solves 0 Data.euclidean D U S δ corr ∧
      ∀ j ≥ 100, ∃ C > 0, ∀ v f w b,
        Small 0 Data.euclidean D U δ 0 v f →
        Small 0 Data.euclidean D U δ 0 w 0 →
        U.EqOn f (Res 0 w - Res 0 v) →
        sobSq j U (w - Data.euclidean) ≤ 1 →
        0 ≤ b → b ≤ 1 → sobSq j U (v - w) ≤ ofReal b ^ 2 →
          sobSq j Set.univ (corr 0 v f) ≤ ofReal (C*b) ^ 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
