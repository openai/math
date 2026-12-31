module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LawDefs
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrFarLawOperators
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ForgetP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Hist
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin.WeylPull

/-!
# The far-field system for Cartan solutions: interface

Given a solution segment in threading gauge, we obtain the far-field PDEs
(`Law.EqAt`) for the perturbations relative to the instantaneous Kerr fields.
This applies near infinity for small parameters, provided the connection
perturbation (Schouten slot excluded) is small at the point considered.

We do not require any smallness of derivatives, curvature, etc. to get
these exact PDEs on the region in question.

`Proof` shows that there is a system meeting this specification; its
leading shape and projections are preset, leaving choices of smooth
extensions irrelevant for use in the estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend

set_option autoImplicit false
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
noncomputable section

open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

abbrev System := Law (V 4) Spin (Frm TAlg)

def preset (s : System) : System :=
  { s with
    shape := weylShape
    drop := forgetP
    split := deep
    cdSplit := contDiff_deep }

structure Spec (s : System) : Prop where
  good : s.Good
  R_LE (u y i) : (s.R u y i).lam = 0 ∧ (s.R u y i).e = 0
  eqAt : ∃ δ > 0, ∀ {h : Hist} {S z}, h.Valid S → z ∈ S →
    UniqueDiffWithinAt ℝ S z →
    (∀ᶠ y in 𝓝[S] z, ∑ i, Thread.X y i • h.errA y i = 0) →
    0 < x z → x z < δ → ‖h.p (z 0)‖ < δ → ‖forgetP (h.errA z)‖ < δ →
    s.EqAt z (h.p (z 0)) (deriv h.p (z 0)) (Spin.ofTwoL ∘ h.errW) h.errA

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend
