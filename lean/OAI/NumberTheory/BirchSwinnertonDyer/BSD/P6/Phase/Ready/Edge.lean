module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Station

/-!
# Edge phase (singleton)

[Station](../Station.lean) implements this interface.
[Played](../Played.lean) provides the accessor.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}

/-- Phase on one short edge. -/
@[no_expose]
noncomputable def Ready.edge (h : Ready P e f F) (hw : (hs.wx u).Valid w) :
    Sat ((P.paint hs).slot w [e.cut]) ((P.paint hs).slot w [e.cut]) (charge e f) := by
  exact (h.exists_performed hw).choose

/-- Phase descended to any slot. -/
def Ready.on (h : Ready P e f F) (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    Sat ((P.paint hs).slot w ps) ((P.paint hs).slot w ps) (charge e f) :=
  (h.edge hw).descend ((P.paint hs).restrict k) ((P.paint hs).restrict k)

lemma Ready.on_self (h : Ready P e f F) (hw : (hs.wx u).Valid w) :
    h.on hw (forced_single e w rfl) = h.edge hw :=
  Sat.descend_self ..

lemma Ready.descend (h : Ready P e f F) (hw : (hs.wx u).Valid w) (k : Forced e w ps)
    {qs} (l : Forced e w qs)
    (r : QSlot.Restr ((P.paint hs).pa w) ps qs) :
    (h.on hw k).descend r r = h.on hw l :=
  Sat.descend_descend ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
