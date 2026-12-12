module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbesOfJetAgreement
import OAI.NumberTheory.EffectiveVojta.Obstruction.ObstructionOfNetworks
import OAI.NumberTheory.EffectiveVojta.Obstruction.NetworkExistence

/-!
# One-target obstruction

The transport networks imply the probe obstruction by a cost bound.
A pair of agreeing jets with the stated degree gain would produce
certified probes, contradicting that obstruction.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

/-- Agreement of Witt jets with the stated degree gain is impossible. -/
public theorem no_jet_agreement : NoJetAgreement :=
  no_jet_agreement_of_probe_obstruction
    (probe_obstruction_of_networks PrimeTransport.networks_exist)

end OAI.NumberTheory.EffectiveVojta.Obstruction
