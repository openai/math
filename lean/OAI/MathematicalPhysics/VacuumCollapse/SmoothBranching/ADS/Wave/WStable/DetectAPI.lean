module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectCheck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.Show

/-!
# Radial detection

Supplies the test shapes with the detection estimate, given the
instantaneous measurements. This is the passage from
ADS to the full visibility
bound as needed here. The estimate works directly for the discrete
dynamics with per-step errors; no flow-limit interchange is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Detect Years WGeo Ultra ZoomCalc
open scoped Real InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

class TuneRead : Prop where
  build [Request] [Design] [Book] [Block] [Rudder] [RudderOK] [BeltLaw] [Dial] [Pace]
      (o : K → KS2 → Fin Dial.size → K)
      (A : Matrix (Fin Dial.size) (Fin Dial.size) K)
      (A' : Hy (Dial.V →L[ℝ] Dial.V))
      (T : Hy (ℝ → S2 → Dial.V)) :
    Shows o A →
    Reads A (knobMatrix A') →
    Models (fun x : K × KS2 => o x.1 x.2) (fun x i => T x.1 x.2 i) →
    Ev (∀ u, 0.8 * ‖u‖^2 ≤ ⟪u, A' u⟫_ℝ) →
    Ev (M ^ (1.001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.999 : ℝ)) →
    ∃ p : Hy Palette, WellPainted p ∧ Ev (Detects Rudder.now.Step A' T p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
