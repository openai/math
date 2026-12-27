module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PaneShot

/-!
# Strict pane gauges

For fixed-axis layout, the band gauge on pane ribbons admits a
calibrated presentation.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

variable {C : Context} {W : WX C} {p : W.Pose}
variable {X : W.α → Ribbon} (h : p.Lays X)

/-- Prelude to general strictness via activation. -/
theorem strict_pane (he : p.leaves = ∅) (hp : ∀ i, (X i).pane = X i)
    (v : W.Plc) (k l : W.Depth) :
    (h.records.capturesB v k l).Strict := by
  exact h.strict_pane_impl he hp v k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
