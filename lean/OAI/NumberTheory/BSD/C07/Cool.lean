module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Payload.Raw

/-!
# Chilled systems to raw payload

The thermoses and one/two-trial thaw operations in a fridge are the
categorical input for the phase construction. Here we turn them into
calibrated phase systems and a common rotation. This is after probing
(and the fuel is made using the probes).
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

open Trial

class Cool [RFClosed] : Prop where
  good_fuel {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
      (hp : P.Good S.k.N) (i : Index) :
    (fuel S E P i).Neutral ∧ 0 < (fuel S E P i).rank
  build {S : ArithSys} [S.A.Dense] [S.A.Trimmed] {E : Geo} {P : Probes E S.A.N}
      (hp : P.Good S.k.N) {K : ℝ}
      (h : ∀ n : ℕ, 0 < n → ∃ F : Fridge S E (Fin n) (fuel S E P), F.Valid K) :
    Nonempty (PayloadRaw S E)

end OAI.NumberTheory.BSD.C07
