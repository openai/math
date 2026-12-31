module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API
public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Proof
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Digit.CatalystClosure
import OAI.NumberTheory.Langlands.Fr.API.Full

/-!
# Recital closure on Observation

As with all closures, depends on the validity of imported kit providers.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

public theorem API.proved [Fr.Observation] : API := by
  exact @Recital.proof Rack.deleteAPI Rack.markGeoAPI Rack.natTransferWorks Rack.transferAPI
    inferInstance Digit.catalystAPI (fun p => Fr.API.proved p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
