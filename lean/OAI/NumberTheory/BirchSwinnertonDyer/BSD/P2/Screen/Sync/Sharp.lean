module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Screen.Sync
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Table


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Screen
open Clone

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type} {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}
    {s t : Screen u P a}

/-- In particular we can read the tables on subrectangles. -/
public lemma Sync.tables (h : Sync s t) (D : Pole × Pole) :
    s.wire.square.table D = t.wire.square.table D := by
  obtain ⟨W,k⟩ := h
  obtain ⟨R,r,_,tag⟩ := W.reads (W.tensor (k D.1) (k D.2))
  have rectangle {E} (g : E ≤ D) :
      R (s.wire.square.cut g) (t.wire.square.cut g) := by
    rw [Wire.square_cut, Wire.square_cut,
      Subobject.tensor_eq_inf, Subobject.tensor_eq_inf (t.wire.cut _)]
    exact r.inf (tag (Card.tag_left _ (WireTag.cut _))) (tag (Card.tag_right _ (WireTag.cut _)))
  funext e
  unfold PairSheet.table
  apply r.size_eq
  induction e with
  | atom M => exact rectangle (inf_le_right : (D-M) ⊓ D ≤ D)
  | inf _ _ ih jh => exact r.inf ih jh
  | sup _ _ ih jh => exact r.sup ih jh

public theorem Sync.sharp (h : Sync s t) (hs : s.wire.square.IsSharp 1) :
    t.wire.square.IsSharp 1 :=
  hs.from_tables h.tables

end BSD.P2.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
