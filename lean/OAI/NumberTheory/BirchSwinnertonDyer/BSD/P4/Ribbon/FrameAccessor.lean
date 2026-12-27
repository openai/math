module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

theorem frame_def (r : Ribbon) (C : Context) :
    r.frame C = Studio.compile r (r.wide C) (r.isSplit C) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
