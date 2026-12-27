module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Savory
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags

namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.P5.Long.Setting.taste_eq (g : BSD.P5.Long.Setting)
    {n : ℤ} (i j : BSD.P4.Rope.Center n) (t : g.Tags) :
    g.taste n i j t = g.savory i j t := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer
