module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Removal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Sharp

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
open BSDSpec.Ports.Appendix Restore

public theorem restore : Restore := by
    constructor
    · exact fun _ _ _ => Restore.compare
    · exact fun _ _ _ _ _ _ => remove
    · exact combines
    · exact fun f _ h hc => stable f h hc.locallyIntegrable
    · exact sharp_example
    · exact of_copolar

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
