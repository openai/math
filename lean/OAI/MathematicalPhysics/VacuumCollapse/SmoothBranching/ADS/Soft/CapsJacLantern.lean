module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacAngel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Read

/-!
# Geometry of the approximate probes

On short windows, an approximate Jacobi column (`angel`) can be
identified with an actual phase perturbation, with a quantitative
error. The latter identifies its optical effect with the desired
variation in the yard gauge modulo pure gauge; the gauge vector vanishes
at the wall and recurs approximately after an optical period.

`Lantern`: contract. Compare ADS X Jacobi calculation and Y soft modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra Micro Years RM Wave.WStable WGeo Action
open scoped Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

abbrev shiftX (ψ : ℝ → ESU → ESU) (p : ESU) : V 4 :=
  Ray.boxCo p (deriv (fun r => Ray.incl (ψ r p)) 0)

abbrev shiftMetric (g : ESU → Mat 4 4) (ψ : ℝ → ESU → ESU) (p : ESU) : Mat 4 4 :=
  deriv (fun r => pull (g (ψ r p)) (Ray.frameJac (ψ r) p)) 0

variable [Request] [Design] [Scene]

def realAngel [Angel] [UIdx] (i : Cal) (c : ℂ) : Wave :=
  (2 : ℂ)⁻¹ • (c • angel i + cbar (c • angel i))

variable [Stage] [Yard] [Lumen]

structure Glow [UIdx] (s : ℝ) (i : Cal) (c : ℂ)
    (u : ESU → Phase) (ψ : ℝ → ESU → ESU) : Prop where
  entry : Entry u
  price : ∀ p ∈ ESU.half, ∀ w : List (Fin 4), w.length ≤ 2 →
    ‖Ederivs w u p‖ ≤ M ^ (-0.021 : ℝ)
  smooth : Cd (line ×ᵐ ESU) ESU ∞ (Function.uncurry ψ)
  zero : ψ 0 = id
  vector : Cm ESU ∞ (shiftX ψ)
  wall : ∀ p, ESU.z p = 0 → shiftX ψ p = 0
  size (p) : p ∈ ESU.half → |p.1 - s| ≤ d⁻¹ → ∀ w : List (Fin 4), w.length ≤ 1 →
    ‖Ederivs w (shiftX ψ) p‖ ≤ M ^ (-0.03 : ℝ)
  step (p) : p ∈ ESU.half → |p.1 - s| ≤ d⁻¹ →
    ‖shiftX ψ (p.1 + 2 * π, p.2) - shiftX ψ p‖ ≤ M ^ (0.85 : ℝ)
  metric (p : ESU) : 0 < ESU.z p → |p.1 - s| ≤ d⁻¹ → ∃ a : ℝ,
    solderVar (pump p).solder (legPart (u p).a) =
      framed (loupe.jade s i c) p + shiftMetric Yard.sky ψ p + a • Yard.sky p

variable [Kit] [Angel]

class Lantern : Prop where
  glow {s : Hy ℝ} {i : HCal} {c : Hy ℂ} :
    Ev (|(s : ℝ)| ≤ M ^ (-1.0014 : ℝ)) → Ev (i.vol ≤ mid / 2) → Ev (‖(c : ℂ)‖ ≤ 1) →
    ∃ u : Hy (ESU → Phase), Ev (∃ ψ, Glow s i c u ψ) ∧
      OBall coarse 1 (entryData u) 1 ∧
      (∀ j : HPane, Galaxy j (paneAt s) →
        OBall puff 1 (tile j (injectU (realAngel i c) - entryData u)) (M ^ (0.9 : ℝ))) ∧
      ∀ j : HPane, Galaxy j (paneAt s) →
        OBall puff 1 (tile j (opK (injectU (realAngel i c)))) (M ^ (0.9 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
