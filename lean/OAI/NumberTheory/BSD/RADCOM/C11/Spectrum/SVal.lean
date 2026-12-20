module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Mass
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Borel
public import OAI.NumberTheory.BSD.RADCOM.MatrixMeasurable

/-!
# Spectral values

The joint value of mass and grade.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev SVal (I : Type) := Mass I × (I → GVal)

end OAI.NumberTheory.BSD.RADCOM.C11
