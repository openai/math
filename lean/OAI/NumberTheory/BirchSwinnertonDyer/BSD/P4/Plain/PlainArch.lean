module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.PlainArchCore

/-!
# Unary representation for scalar scans
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log

public theorem Plain.hasArch {α : Type} (R : Realization) [R.World]
    (b : Budget α) (B : α → AxBlock ℝ Unit) :
    (Plain.scan R b B).HasArch := by
  exact Plain.hasArchCore R b B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
