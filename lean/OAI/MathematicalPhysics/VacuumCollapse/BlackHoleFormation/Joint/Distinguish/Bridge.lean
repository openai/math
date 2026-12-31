module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Conformal

/-!
Conformal regularity bridge for VI joint.

Throughout the joint theorem, exclusions of smooth conformal immersions
between smooth spacetimes imply exclusions of C¹ conformal immersions (and
of course of C² conformal diffeomorphisms) by `BridgeAPI.smooth`.
This also applies locally, without chronology hypotheses. Uses intrinsic chronology
`Future.ComparisonAPI` on local strongly causal neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

open SmoothBranching
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

public class BridgeAPI : Prop where
  smooth {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N} {f : M → N} :
    g.Regular ∞ U → h.Regular ∞ W →
    MapsTo f U W → CdOn M N 1 f U →
    (∀ x ∈ U, (jac M N f x).det ≠ 0) →
    (∀ x ∈ U, ∃ c : ℝ, 0 < c ∧ pull (h.mat (f x)) (jac M N f x) = c ^ 2 • g.mat x) →
    Future.Conformal M N g.mat h.mat U W f

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
