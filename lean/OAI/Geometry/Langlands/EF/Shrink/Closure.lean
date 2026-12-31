module

public import OAI.Geometry.Langlands.EF.Shrink.API
public import OAI.Geometry.Langlands.EF.Expanders
public import OAI.Geometry.Langlands.EF.TemplateAPI
import OAI.Geometry.Langlands.EF.Shrink.Motion.Closure
import OAI.Geometry.Langlands.EF.Shrink.Motion.Scales
import OAI.Geometry.Langlands.EF.Shrink.Loop.Run
import OAI.Geometry.Langlands.EF.Shrink.Seed.Closure
import OAI.Geometry.Langlands.EF.Shrink.Planner.Final
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Optimizer
import OAI.Geometry.Langlands.EF.Shrink.ShapeClosure

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

theorem shrink {W : World} (et : Expanders W)
    (tp : TemplatePrinciple (@W.Has)) : Theorem := by
  obtain ⟨f, laws⟩ := Motion.fees
  exact Loop.solve Seed.seed Planner.claim Motion.claim Motion.ample <|
    Estimate.optimizer (@W.Has) (fun _ _ h => h.nonneg) tp (shapeAPI et)

end OAI.Geometry.Langlands.EF.Shrink
