module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Proto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Resample


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

theorem BSD.H.protoExists (K : Type) [Field K] [NumberField K] [Places K] :
    ProtoExists K := by
  exact BSD.Flat.Envelope.exists_proto K

end OAI.NumberTheory.BirchSwinnertonDyer
