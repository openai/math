module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Mixed tape and physical system together
Without additional literal payload or persistence statement; compare
full simultaneous mixed:raw.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

class DaylightAPI : Prop where
  daylight [HaveSun] (B : Base) [B.Valid] (T : PlaceTower) :
    ∃ s : Spindle B.R, ∃ d : Flow B s, ∃ P : BX.Physical B T,
      s.Valid B.pal Set.univ 1 ∧ d.Good T ∧ P.Valid ∧
        Marking.Joint (d.marking T ⊔ P.marking)

export DaylightAPI (daylight)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
