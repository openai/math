module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Recover
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Tight

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

theorem probing : Probing := by
  exact ⟨Probe.recover, Target.tight_elliptic⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
