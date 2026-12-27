module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.March

/-!
# Getting a receipt for reading out to longer lengths
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Draft
variable {α : Type} {b : Budget α}

variable {C : Context} {P : Primary}
  {B : α → AxBlock ℝ Unit} {c : α → ℝ} (u : Draft C P b B () c)
  (d : OTb b.loose Unit) (s : Cut (Ctrl b.loose.u ℝ))
variable {u d s}

public theorem Ready.receipt (r : u.Ready d s)
    (hw : Subquad b.loose.u (u.ratio d)) :
    Nonempty (u.Receipt d s) := by
  exact r.receipted hw

public theorem Ready.plain (r : u.Ready d s)
    (hw : d.width () = u.rent) :
    ∃ g : u.Recovery d s, g.n = 1 := by
  exact r.plain_rent hw

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
