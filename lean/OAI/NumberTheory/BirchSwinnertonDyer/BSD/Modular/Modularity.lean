module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.WeakAPI

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG.Arrival

/-!
# Modularity theorem (weak form)

Supplying the weak modularity input for other parts of the proof.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

theorem modularity (E : EC ℚ) : Weak E := by
  exact ECG.arrive E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
