module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.RoutesImpl.RoutesImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive

open BSD.P5.Lie

/-- Route existence via geometric bridges. -/
public theorem routes {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a) :
    PathBand.Routes M.labelRules := by
  exact RoutesImpl.routes M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive
