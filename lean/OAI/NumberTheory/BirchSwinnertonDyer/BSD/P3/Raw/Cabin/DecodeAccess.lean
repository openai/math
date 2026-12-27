module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Recorder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Decode

/-! Decoder accessor. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

lemma decoder_eq {C : P4.Context} (b : Cabin C) : b.decoder = b.recorder := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
