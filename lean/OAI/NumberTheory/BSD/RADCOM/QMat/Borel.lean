module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Canonical measurable space on quaternion matrices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ : Type}

instance : MeasurableSpace (QMat ι κ) := borel _

instance : BorelSpace (QMat ι κ) := ⟨rfl⟩

end OAI.NumberTheory.BSD.RADCOM.QMat
