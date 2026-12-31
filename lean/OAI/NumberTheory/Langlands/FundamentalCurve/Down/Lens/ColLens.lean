module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree

/-! Comparators on column lenses. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Lens

open scoped Ac
open Spindle

variable {C D : Ac} {X : C} {Y : D} {F : AF C D} (x : Lens F X Y) (c : Col)

private theorem inc_col (j : c.pos) :
    x.send (x.col c) ((c.pack X).inc j) = (c.pack Y).inc j := by
  induction c with
  | zero => cases j
  | one => exact x.send_aid
  | plus c d a b =>
    rcases j with i|i
    · change x.send ((x.col c).plus (x.col d)) ((c.pack X).inc i ≫ₐ bip.inl) = _
      rw [x.send_seq (x.col c), send_inl, a]; rfl
    · change x.send ((x.col c).plus (x.col d)) ((d.pack X).inc i ≫ₐ bip.inr) = _
      rw [x.send_seq (x.col d), send_inr, b]; rfl

theorem col_eq :
    (x.col c).i = ((c.iso x.i.symm).trans (c.af F X)).symm := by
  apply IsoA.ext
  apply ((c.pack X).af F).ext_out
  intro j
  have e : ((c.pack X).af F).inc j ≫ₐ (x.col c).i.hom = x.i.hom ≫ₐ (c.pack Y).inc j := by
    rw [← x.inc_col, commute]; rfl
  rw [e]
  change _ = _ ≫ₐ ((c.pack X).af F).map (c.pack (F X)) (aid _) ≫ₐ
    (c.pack (F X)).map (c.pack Y) x.i.hom
  rw [Pack.map_seq, Pack.inc_map, Mor.aid_seq]

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
