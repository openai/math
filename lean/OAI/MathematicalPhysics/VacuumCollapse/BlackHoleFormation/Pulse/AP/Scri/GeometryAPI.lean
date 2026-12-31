module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Insignia

/-!
# Reading news at scri

Geometric meaning of the prescription via `Bridge.aimed`. This checks
exactly the round mark used to define incoming radiation. The check is in
the AP chart, so the results may also be used after conformal gauge and
coordinate changes as in `News.Insignia.gauge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

/-- AP description around a point of past null infinity, required only
on the physical side; no assumption on the expansion. -/
structure Gear (L : Tilt) (g : V 4 → Mat 4 4) (s : Pt → State) (p : Sky) : Prop where
  frame : p.2 ≠ 0
  metric : Coord.IsMetricAt 1 g (event (here p))
  equiv : IsEquiv s
  diff : DifferentiableAt ℝ s (here p)
  full : FullAt 1 (lapse L) s (here p)
  match_g : ∀ᶠ q in 𝓝 (here p), 0 ≤ q.w →
    cg (lapse L) s (event q) = g (event q)
  aligned : ∀ᶠ q in 𝓝 p, (s (here q)).z 0 = basis 1 ∧ (s (here q)).k 0 = 0

/-- Cartesian representative of a sphere vector in AP chart coordinates. -/
def meridian (i : Fin 3) (z : V 4) : V 4 :=
  tx 0 ((2 - x z) • ((Pi.single i 1 : V 3) - ang z i • ang z))

class ReadAPI : Prop where
  /-- With normalized frame, matching the readout `t 2` is equivalent to
  prescribing the geometric shear in the bridge's marking. -/
  insignia_iff {L T g s p} {B : Bridge} {σ} :
    Sweep T L → B.Good → Gear L g s p → News.AngularAt σ (B.cast T p) →
    (News.Insignia g B.scale (B.mark T) σ (B.cast T p) ↔
      (s (here p)).t 2 = B.aimed σ T p)

  /-- Expansion normalization in frame terms. -/
  gauge {L T g s p} : Sweep T L → Gear L g s p →
    (let z := event (here p)
     fderiv ℝ (fun y => ∑ i : Fin 3, bil (g y) (meridian i y) (meridian i y))
        z (depthVec z) = 0) →
    Gauge (s (here p))

  /-- For calibration: a Schwarzschild metric near the cut. -/
  schwarz (m : ℝ) {g : V 4 → Mat 4 4} {p : Sky} {B : Bridge} {σ} :
    p.2 ≠ 0 → B.Good → Coord.IsMetricAt 1 g (event (here p)) →
    (∀ᶠ z in 𝓝 (event (here p)), ∀ ξ η, bil (g z) ξ η =
      -(x z ^ 2 * (1 - 2 * m * x z)) * ξ 0 * η 0 -
        (ξ 0 * fderiv ℝ x z η + η 0 * fderiv ℝ x z ξ) +
          (fderiv ℝ ang z ξ) ⬝ᵥ (fderiv ℝ ang z η)) →
    News.AngularAt σ (B.cast straight p) →
    (News.Insignia g B.scale (B.mark straight) σ (B.cast straight p) ↔
      B.aimed σ straight p = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
