module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRotDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Delay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRot
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reference seam transition
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt

/-- Future to past cylinder; tortoise delay plus differential rotation.
Matches the linear Kerr fields through first order in `a`. -/
def reference (a : V 3) (p : Pt) : Pt :=
  let w := p.ap.w
  let v := Handoff.delay w - p.ap.v
  ((Real.log v, v * w), rotLift a (Handoff.turn w) p.q)

lemma reference_turn (a c p) :
    reference a (AP.Pt.turn c p) = AP.Pt.turn c (reference a p) :=
  Prod.ext rfl (rotLift_smul ..)

/-- Past v along reference. -/
def refV (p : Pt) := Handoff.delay p.ap.w - p.ap.v

lemma contDiffAt_refV {n : ℕ∞ω} {p : Pt} (hw : p.ap.w ≠ 0) (hg : 1 - 2 * p.ap.w ≠ 0) :
    ContDiffAt ℝ n refV p :=
  ((Handoff.cd_delay hw hg).comp p (contDiffAt_ap p).fst.snd).sub
    (contDiffAt_ap p).fst.fst

lemma contDiffAt_reference {n : ℕ∞ω} (a) {p : Pt}
    (hw : p.ap.w ≠ 0) (hg : 1 - 2 * p.ap.w ≠ 0)
    (hv : Handoff.delay p.ap.w - p.ap.v ≠ 0) :
    ContDiffAt ℝ n (reference a) p := by
  have c := contDiffAt_refV (n := n) hw hg
  have d := (contDiffAt_ap (k := n) p).fst.snd
  have t := (Handoff.cd_turn hg).comp p d
  exact ((c.log hv).prodMk (c.mul d)).prodMk
    (contDiffAt_rotLift contDiffAt_const t contDiffAt_snd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
