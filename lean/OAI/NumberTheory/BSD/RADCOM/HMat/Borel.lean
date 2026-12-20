module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel algebra on quaternionic Hermitian matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

instance {ι : Type} : MeasurableSpace (HMat ι) := borel _

instance {ι : Type} : BorelSpace (HMat ι) := ⟨rfl⟩

end OAI.NumberTheory.BSD.RADCOM.HMat
