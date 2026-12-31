module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Physical interpretation of AP fields: interface

Assume the lemma class `[PhysicalAPI]`, supplied by `Phy.physicalProvider`.

* Cartesian coordinates: `event`, `liftPt`, `vrow`.
* Metric `cg`, its algebra and derivatives.
* `ricci_pg`: physical vacuum.

The vacuum result is local: AP equations need only hold on a neighborhood,
with the right equivariance along fibers. See `Phy` lemmas for some stronger
variants (e.g. `cd_cg` for analytic data too).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Kerr (polar x ang)
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Filter
open scoped Topology

class PhysicalAPI : Prop where
  x_event {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) : x (event p) = p.w
  ang_event {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) : ang (event p) = n p.u
  event_turn {p : Pt} (hu : p.u ≠ 0) {c : ℂ} (hc : c ≠ 0) : event (p.turn c) = event p

  liftPt_ne {z : V 4} (hz : x z < 2) : (liftPt z).u ≠ 0
  event_liftPt {z : V 4} (hz : x z < 2) : event (liftPt z) = z
  liftPt_event {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∃ c, c ≠ 0 ∧ liftPt (event p) = p.turn c

  event_section {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) :
    ∃ f, ContDiffAt ℝ ∞ f (event p) ∧ f (event p) = p ∧
      ∀ᶠ z in 𝓝 (event p), event (f z) = z

  cd_event {k : ℕ∞ω} {p : Pt} (hu : p.u ≠ 0) : ContDiffAt ℝ k event p

  -- Vector components
  vrow_depthVec {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) :
    vrow p (depthVec (event p)) = X
  vrow_polar {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    let b := dyad p.u (fderiv ℝ ang (event p) ξ)
    vrow p ξ = quad (ξ 0 : ℂ) b (conj b) (fderiv ℝ x (event p) ξ)

  -- Metric
  bil_gmat (l : ℝ) (s : State) (p : Pt) (ξ η : V 4) :
    bil (gmat l s p) ξ η = gval l s p ξ η
  bil_gmat_depthVec (l : ℝ) (s : State) {p : Pt}
      (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    bil (gmat l s p) (depthVec (event p)) ξ = -(l * ξ 0)
  lorentz_gmat {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2)
      {l s} (hg : State.Good s p.w l) : Lorentz (gmat l s p)

  /-- Dual metric in AP components. -/
  bil_invgmat {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2)
      {l s} (hg : State.Good s p.w l)
      {α : V 4} {r : Row} (hr : ∀ ξ, pair r (vrow p ξ) = (α ⬝ᵥ ξ : ℝ)) :
    bil (gmat l s p)⁻¹ α α =
      -2 * (r 3 * pair r (s.Y p.w l)).re + 2 * Complex.normSq (pair r (s.Z p.w))

  cg_event {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) {l : Pt → ℝ} {s : Pt → State}
      (hl : InvAt l p) (hs : EquivAt s p) :
    cg l s (event p) = gmat (l p) (s p) p

  -- Time orientation in the AP chart
  good_oriented {g : V 4 → Mat 4 4} {z : V 4} (hz : x z < 2)
      (hg : Lorentz (g z)) {l : ℝ} (hl : 0 < l)
      (cross : ∀ ξ, bil (g z) (depthVec z) ξ = -(l * ξ 0)) :
    ((oriented g).cone z).Good ∧ (oriented g).causal z (depthVec z)

  cont_oriented {g : V 4 → Mat 4 4} {z : V 4} (hz : x z < 2)
      (good : ∀ᶠ y in 𝓝 z, ((oriented g).cone y).Good)
      (hg : ContinuousAt g z) :
    ContinuousAt (oriented g).cone z

  -- Smoothness
  cd_vrow {k : ℕ∞ω} {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    ContDiffAt ℝ k (fun q => vrow q ξ) p

  cd_gmat {k : ℕ∞ω} (l : ℝ) (s : State) {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) :
    ContDiffAt ℝ k (fun z : ℝ × State × Pt => gmat z.1 z.2.1 z.2.2) (l, s, p)

  cd_cg {k : ℕ∞ω} {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2)
      {l : Pt → ℝ} {s : Pt → State}
      (hl : ContDiffAt ℝ k l p) (hs : ContDiffAt ℝ k s p) (hk : k ≤ ∞)
      (he : ∀ᶠ q in 𝓝 p, InvAt l q ∧ EquivAt s q) :
    ContDiffAt ℝ k (cg l s) (event p)

  -- Vacuum equation in the physical interior
  ricci_pg {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) (hw0 : p.w ≠ 0)
      {l : Pt → ℝ} {s : Pt → State}
      (hl : ContDiffAt ℝ 2 l p) (hs : ContDiffAt ℝ 2 s p)
      (eqs : ∀ᶠ q in 𝓝 p, InvAt l q ∧ EquivAt s q ∧ FullAt 1 l s q) :
    Coord.ricci (pg l s) (event p) = 0

export PhysicalAPI (x_event ang_event event_turn liftPt_ne event_liftPt liftPt_event
  event_section cd_event vrow_depthVec vrow_polar
  bil_gmat bil_gmat_depthVec lorentz_gmat bil_invgmat cg_event
  good_oriented cont_oriented cd_vrow cd_gmat cd_cg ricci_pg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
