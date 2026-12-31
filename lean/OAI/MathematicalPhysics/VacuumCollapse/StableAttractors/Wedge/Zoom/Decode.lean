module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Regularity of zoom labels
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Ray Set Filter Topology

variable (Z : Zoom)

/-- Aligned chart a global C³ time-preserving diffeomorphism. -/
structure Charted : Prop where
  reg : COn 3 Z.chart univ
  inverse : COn 3 Z.unchart univ
  time : ∀ x, Z.chart x 0 = x 0
  left : Function.LeftInverse Z.unchart Z.chart
  right : Function.RightInverse Z.unchart Z.chart

/-- Echo time period `L`. -/
structure Echo (L : ℝ) : Prop where
  chart (x : X 4) : Z.chart (x + X.cons L 0) = Z.chart x + X.cons L 0
  unchart (x : X 4) : Z.unchart (x + X.cons L 0) = Z.unchart x + X.cons L 0
  g : Periodic Z.g L

/-- Variables for smooth dependence of labels: center, launch time, phase. -/
abbrev Launch := ℝ × ℝ × Phase 3

/-- Uncurried label. -/
def aim (a : Launch) : Phase 3 := Z.label a.1 a.2.1 a.2.2

/-- Uncurried observation at a query time. -/
def view (u : ℝ) (a : Launch) : Phase 3 := Z.sample a.1 a.2.1 a.2.2 u

/-- Injective labeling per slice, C¹ on basin, limiting in C¹. -/
structure Decodes : Prop extends Z.Charted where
  nhds {t p} : Z.Basin t p → ∀ᶠ q in 𝓝 (t, p), Z.Basin q.1 q.2
  aim {t p} (c : ℝ) : Z.Basin t p → CAt 1 Z.aim (c, t, p)
  cv {t c p} {u : ℋ ℝ} {a : ℋ Launch} (hp : Z.Basin t p)
    (ha : Cv a (c, t, p)) (hu : Tendsto @u curU atBot) :
    CvJet 1 (Z.view u) a Z.aim (c, t, p)
  injOn (c t : ℝ) : InjOn (Z.label c t) {p | Z.Basin t p}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom
