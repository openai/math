module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Small

/-!
# Strict layout captures

The gauges of ribbon wires are strict: for families laid out in a light
window, captured raw coordinates are concrete throughout. The stronger
heavy-window statement holds for bands (thus, in particular, giving
efficient scalar estimates there).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

variable {C : Context} {W : WX C} {p : W.Pose}
variable {X : W.α → Ribbon} (h : p.Lays X)

/-- Bands are concrete, including in heavy windows. -/
theorem strictB (v : W.Plc) (k l : W.Depth) :
    (h.records.capturesB v k l).Strict := by
  exact h.glassB v k l

/-- In light windows all captures are concrete. -/
theorem strict (light : W.b.Light) : h.records.Strict := by
  exact h.glass light

/-- In light windows the layouts are polished. -/
theorem polished (light : W.b.Light) : h.records.Polished := by
  refine ⟨h.stable,?_⟩
  intro V s hyv
  have hs := (h.step s).strict (light.reindex s.linLe.le)
  -- transfer across the equality of wire boxes
  have go {x y : V.WireBox} (e : x = y)
      {X : V.α → TreeWire C} {a : x.Records X} {b : y.Records X} :
      a.Strict → b.Strict := by cases e; exact id
  exact go (h.wireBox_step s) hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
