module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ForestValid

/-!
# Records of poses

For each layout the actual ribbon wires are recorded in the window
(i.e., wire validity, geometric match, box validity). This is the
pre-strictness recorded-wire API.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

variable {C : Context} {W : WX C} {p : W.Pose}
variable {X : W.α → Ribbon} (h : p.Lays X)

/-- The layout records the actual wires. -/
theorem records : h.wireBox.Records (fun i => (X i).wire C) :=
  ⟨h.shows,h.valid_layout,fun i => (h.valid i).wire⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
