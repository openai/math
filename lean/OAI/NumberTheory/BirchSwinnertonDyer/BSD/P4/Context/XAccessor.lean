module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MakeAssembly
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.X

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open P2 Log

theorem Xleg_eq (C : Context) {α I : Type} [Fintype I] [LinearOrder I]
    (b : Budget α) (B : α → AxBlock ℝ I) (w : α → Wrd I) :
    C.Xleg b B w = (C.model.legPack b B w).val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
