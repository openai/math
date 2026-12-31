module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer.Aligned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterBerth

/-!
# Cap placement API

PRS I.D, I.G. Using the staircase we produce caps for each sufficiently
high distinguished anchor:

* `Outer.Moves`: a matched pair of exterior radial solutions;
* `Center.Stage`: a core exact in the effective theory, agreeing with
  a constant metric near the tip and converging exponentially to
  the prescribed Cartesian seed of the anchor at infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section

class Props : Prop where
  deliver {test : Pair.Test} {p : ℝ → Pair} {B : Pair → Box} {t : ℝ} {n : ℕ} :
    Seam.ColumnsGood test → Pair.Stair test p → Box.Maker B →
    0 < t → Pair.Distinguished test (p t) → 10 ≤ n → (∀ i, (p t).Small i (n+500)) →
    Outer.Moves n (p t) ∧ ∃ y G, Cone.Center.Stage n y (B (p t)).seed G

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
