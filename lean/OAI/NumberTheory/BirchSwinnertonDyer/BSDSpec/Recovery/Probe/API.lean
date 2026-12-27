module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Interface
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Final

/-!
# Forecast readout from the logarithmic-derivative estimator
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe

theorem centerResult : CenterResult := by
  exact Readout.center

theorem scanResult : ScanResult := by
  exact Readout.scan

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
