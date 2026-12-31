module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Leakage criterion

The public properties of the score used in degree continuation
(ADS Y). We need an **internal** continuous score proxying an
**external** bandwidth condition. The bridge only goes one way:
small score yields a bandwidth approximation for the field pair.
It is a weak approximation as regards very high frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years Ultra RM Micro Filter
open scoped Topology

/-- Weak size of a leakage residual (use on L²). -/
def weakSize [Period] (x : RunField) : ℝ :=
  wnorm 1 (wavePart x) + wnorm (temp (-0.5)) (ellPart x)

variable [Request] [Design] [Scene] [Pace] [Meter]

/-- Contract: continuity, initialization and meaning of the score. -/
class MeterAPI : Prop where
  /-- Continuity, also as the duration varies. -/
  tendsto_score :
    Ev (∀ [Horizon] (_ : TimeOK) {α : Type} {l : Filter α} {t : α → ℝ}
      {x : RunField} {y : α → RunField},
      Tendsto t l (𝓝 tT) →
      WLimit 1 y l x →
      Tendsto (fun a => letI : Horizon := ⟨t a⟩; score (y a)) l (𝓝 (score x)))

  /-- In particular, if a run is very regular it scores as negligible. -/
  primer [Span] [GoodSpan] {x : Hy RunField} (hx : Bw 1 1 x) : score x ≺[coarse] 1

  /-- Score produces an approximation with boot widths. -/
  approximate [Span] [GoodSpan] {x : Hy RunField}
      (hx : OBall coarse 1 x 1) (ha : Ev (Aligned 0.01 x)) (i : HPane) :
    ∃ b : Hy RunField, Around b i ∧ Ev (Aligned 0.04 b) ∧
      Bw (bootL (mark i)) (bootP (mark i)) b ∧
      wnorm 1 b ≲[faint] wnorm 1 (Wide i x) ∧
      W (mark i) * weakSize (Wide i x - b) ≲[faint] score x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
