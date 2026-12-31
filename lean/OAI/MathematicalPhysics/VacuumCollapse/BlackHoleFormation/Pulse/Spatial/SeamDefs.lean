module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Shared

/-!
# Seam between past and future wedges

Transitions are recorded on the spin bundle. The exact relation is on
the physical metrics (no conformal ambiguity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt

namespace Seam
open SmoothBranching

/-- Projection from either spatial cylinder to that wing's Cartesian AP chart. -/
def project (p : Pt) : V 4 := event p.ap

/-- Physical first fundamental form through a cylinder map. -/
def fundamental (s : AP.Pt → State) (φ : Pt → Pt) (p d e : Pt) : ℝ :=
  let τ := project ∘ φ
  bil (pg (fun _ => 1) s (τ p)) (fderiv ℝ τ p d) (fderiv ℝ τ p e)

end Seam

/-- Exact seam relation at a future cylinder point.

Aperture bounds correspond to 0.95 ≤ x ≤ 1 (and a small neighborhood).
In particular the image lies in the interior of the past wing. -/
structure SeamAt (past future : AP.Pt → State) (φ : Pt → Pt) (p : Pt) : Prop where
  smooth : ContDiffAt ℝ ∞ φ p
  equiv : ∀ c : ℂ, c ≠ 0 → φ (AP.Pt.turn c p) = AP.Pt.turn c (φ p)
  ne : (φ p).q ≠ 0
  x : (φ p).x ∈ Set.Ioo (9/10) (6/5)
  t : |(φ p).t - p.t| < 1/4
  metric : Seam.fundamental future id p = Seam.fundamental past φ p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
