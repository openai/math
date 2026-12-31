module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Rate

/-!
# Critical approximants

Service of the front approximation to other parts of the reversal, at
hot windows. It gives the `Stellar` condition on local representatives,
using the bootstrap bound on the accuracy of the approximation.

This is useful particularly before restoring leakage; one only has to
estimate an error in the pair norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]

variable [Vessel] [Bench] [Tow] [Action.Kit] [RakeData]

class Channel : Prop where
  star [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
      {i : HPane} (hi : Hot i)
      {β : Hy ℝ} (nonneg : Ev (0 ≤ β))
      (lo : N ^ (-eps) ≲[faint] β) (hi' : β ≲[faint] 1)
      {y : Hy RunField}
      (around : Around y i)
      (bw : ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧ Leak.Bw (N ^ 20) p y)
      (mirror : Ev (reflectRun .wall y = y))
      (cone : Ev (InCone 0.3 (wavePart y)))
      (tt : Ev (IsTT (wavePart y)))
      (err : W (mark i) * DNorm (y - Wide i pairX) ≲[faint] β) :
      Null.Stellar i ((allowance (mark i))⁻¹ • y) β

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch
