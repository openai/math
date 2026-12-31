module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay

/-!
# Splicing

We clip the metric: outside a small neighborhood of the axis keep
the whole metric from the ribbon construction, while on deep inner
shells keep only the regular part and add the explicit deep pulses.
Compare EClip and ECouple.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch] [Cur]

namespace Splice

/-- Size of aligned displacement from the axis. -/
def size (y : X 4) : ℝ :=
  max ((drum 100).ρ y) |(drum 100).v y|

def bell (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x ^ 2)

/-- Cutoff around the axis at radius about 1/a. -/
def cutoff (a : ℝ) (y : X 4) : ℝ :=
  bell (a * (drum 100).ρ y) * bell (a * (drum 100).v y)

/-- Fixed Eulerian splice cutoff. -/
def chip (x : X 4) : ℝ :=
  cutoff (K.val ^ (0.4 * p)) (chartInv x)

end Splice

/-- Metric with deep pulses spliced to outer solution on the wedge. -/
def splice (B outer sparkSum : TenF) : TenF :=
  fun x => Splice.chip x • (B x + sparkSum x) + (1 - Splice.chip x) • outer x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
