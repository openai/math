module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasGauge

/-!
# Exterior data before alignment

Intermediate conditions for the launch backgrounds.
Here an exterior comes with its smooth comparison fill but is not
in normal gauge; nor are we yet asking for a seed version working
in both time directions. We are in an EF convention with clock
towards the physical past, centered at the event. See also `Arena`.

`PortraitAPI` specifies the result of the exterior construction
needed for alignment (with further seams for e.g. the chamber).
The data are used after taking the diagonal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Canvas Launch
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

structure Backdrop where
  g : V 4 → Mat 4 4
  fill : V 4 → Mat 4 4
  mass : ℝ

/-- For the second end comparison: go from future EF chart into past EF chart.
Used at core radii. -/
def flipEF (μ : ℝ) (p : V 4) : V 4 :=
  tx (-p 0 - 2 * massDelay μ (rad (sp p))) (sp p)

structure Backdrop.IsModel [Request] [Design] [Scene] (δ ε : ℝ) (d : Hy Backdrop) : Prop where
  δ_pos : 0 < δ
  δ_le : δ ≤ 0.01
  world : World δ d.g
  mass : d.mass - 1 ≺ 1
  fill_basic : Ev (∀ p ∈ Canvas.tube 0.5, Basic 1 ∞ d.fill p)
  fill_close {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.5) →
    AllJetAt .base (M ^ ε) (d.fill - emptyMetric) p
  fill_center : ‖d.fill 0 - eta 4‖ ≲[bh] m
  residual {p : Hy (V 4)} : Ev (|p 0| ≤ 0.2 ∧ rad (sp p) ≤ 0.2) →
    AllJetAt bh m
      (fun q =>
        let γ := phys 1 d.fill
        Coord.ricci γ q + (3 : ℝ) • γ q)
      p

  leading {p : Hy (V 4)} :
    Ev (rad (sp p) ≤ 0.2 ∧ |p 0| ≤ 0.5 ∧ |p 0| ≤ 10^10 * rad (sp p)) →
    m ≺[bh] rad (sp p) →
    AllJetAt bh (m + (m / rad (sp p)) ^ 2)
      ((phys 1 d.g - phys 1 d.fill - massFront d.mass) ∘ win p) 0
  far {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.5 ∧ 0.1 ≤ rad (sp p)) →
    AllJetAt bh m (d.g - d.fill) p

class Portraits [Request] [Design] [Scene] where
  δ : ℝ
  ρ : ℝ
  portrait : Hy Backdrop
  twist : Hy Twist

export Portraits (portrait)

class PortraitAPI [Request] [Design] [Scene] [Portraits] : Prop where
  ρ_pos : 0 < Portraits.ρ
  ρ_lt : Portraits.ρ < 0.00001
  model : Backdrop.IsModel Portraits.δ 0.43 portrait

  aligned : Ev (Portraits.twist.Aligned portrait.g)
  twist_close {x : Hy ℝ} : Ev (|x| ≤ 0.5) →
    AllJetAt .base (M ^ (0.43 : ℝ)) (Portraits.twist.clock - id) x ∧
    AllJetAt .base (M ^ (0.43 : ℝ)) (fun y => Portraits.twist.rot y - 1) x

  past : ∃ s : Hy Station, Station.Good Portraits.ρ s ∧
    Station.Matches Portraits.ρ s (corePhysical portrait.g)
  future : ∃ s : Hy Station, Station.Good Portraits.ρ s ∧
    Station.Matches Portraits.ρ s
      (Coord.pullback (flipEF portrait.mass) (corePhysical portrait.g))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
