module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News

/-!
# Pairs of news and shear

These are in the fixed marking in the (final physical) station units;
scaling has already been absorbed if coming from computations in old or AP units.
We include both to make it simple to discuss changes purely to late data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

abbrev Notice := News × News

namespace Notice
variable (x : Notice)

abbrev f : News := x.1
abbrev σ : News := x.2

structure Good : Prop where
  smooth : x.f.Smooth
  shear : x.σ.Smooth
  primitive : News.Primitive x.σ x.f

/-- An additive change entirely after a given straight cut. -/
def Late (B : Bridge) (a : ℝ) : Prop :=
  ∀ v ≤ a, ∀ n ∈ News.sky, x.σ (B.send v n) = 0

end Notice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
