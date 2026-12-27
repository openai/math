module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlainResImpl

/-!
# Restrictions at plain rectangles
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
open P2

variable {C : Context} {D E : C.R.Rect}

lemma plain_refines_iff : (C.plain D).cell.Refines (C.plain E).cell ↔ D ≤ E :=
  ⟨fun h => (LegTwist.rectangle_le_rectangle ..).mp h.d,
    fun h => .of_subset rfl ((LegTwist.rectangle_le_rectangle ..).mpr h) fun _ a => a⟩

lemma Plain.res (hd : C.Plain D) (he : C.Plain E) (p : D ≤ E) :
    (C.plain D).res (C.plain E) = Box.inc C.specs p := by
  exact hd.res_impl he p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
