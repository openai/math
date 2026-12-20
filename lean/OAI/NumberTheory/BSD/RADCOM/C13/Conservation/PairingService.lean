module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.SingleService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Gram
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral

/-!
# Quaternionic pairing identity for conservation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

class PairingService : Prop where
  pairing {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {Y : Tests T W.N}
      {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw Q} :
    Y.Good → Base M A H B ta tw Q →
    H.gram Y.c W.d 0 = Q →
    Pairing M A H B ta tw (cutGram A.gen Y.g)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
