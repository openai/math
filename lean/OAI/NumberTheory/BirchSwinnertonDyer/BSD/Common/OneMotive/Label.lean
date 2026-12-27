module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive

open BSD.P5.Lie

/-- Path labels for a mark. -/
def labelRules {Y : GS ℚ} {a : Shape} (M : OneMotive Y a) :
    PathBand.LabelRules M.shape where
  left x := M.proj x = 0
  right v x := M.proj x = M.proj v
  translate m γ := M.Transform γ.gal m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive
