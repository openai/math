module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Office
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Tidebag.Port

/-!
# Testing split monomorphism with a pin batch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open P2 P4 Log BSD.Bound _root_.CategoryTheory CategoryTheory SharedCat Twist

variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
  {B : α → AxBlock ℝ Unit} {c c' : α → ℝ}

lemma Bill.inspect (u : Bill C P b B () c) (v : Bill C P b B () c')
    (h : c ≤ c') (d : OTb b.loose Unit) (f : Fringe b.loose) (cash : Bool)
    (hfees : ((u.ward d).opt cash).Paid ((v.ward d).opt cash) ((Γmap (u.jump v)).app d))
    (hc : Concentrated u.dress.Y d)
    (hw : d.width () + u.rent ≤ mass f.total)
    (hpins :
      let u' := u.pull f.drop
      let v' := v.pull f.drop
      let seat : List (Cut (OTb f.top Unit)) := [unaryCut () ⟨f.piece, f.piece_nonneg⟩]
      (((u'.dress.slot seat).ward (f.up d)).opt cash).PSM
        (((v'.dress.slot seat).ward (f.up d)).opt cash)
        ((Γmap (QSlot.map seat (u'.jump v'))).app (f.up d))) :
    ((u.ward d).opt cash).PSM ((v.ward d).opt cash) ((Γmap (u.jump v)).app d) := by
  exact Tidebag.detect u (Tidebag.fringe f) d (fringe_batch f) cash v h hfees hc hw hpins

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
