module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SamePush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector

/-!
# Point equations in windows
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log _root_.CategoryTheory CategoryTheory
variable {C : Context} (W : WX C)

attribute [local instance] Vec.pushId Vec.pushComp

section
variable {g : Glaze}

lemma same_pushVP_id : Vec.SamePush ((Glaze.Chg.id g).pushVP W) (𝟭 _) :=
  .of_unit (Glaze.Chg.id_pushVP W) .rfl

lemma same_change_id : Vec.SamePush ((Glaze.Chg.id g).change W) (𝟭 _) :=
  W.same_pushVP_id.change.trans (.change_id _)

variable (k : g.Chg) (l : k.Over)

lemma same_pushVP_trans :
    Vec.SamePush ((k.trans l).pushVP W) (k.pushVP W ⋙ l.pushVP W) :=
  .of_unit (k.trans_pushVP W l) .rfl

lemma same_change_trans :
    Vec.SamePush ((k.trans l).change W) (k.change W ⋙ l.change W) :=
  (W.same_pushVP_trans k l).change.trans (.change_comp _ _)

end

section
variable (g : Glass C.R) (w : W.α → Wrd W.I)

lemma moreX_id_pt (p : Pt (W.XG g w)) : (W.moreX g (.id _) w).pt p = p := by
  rw [moreX_id]
  exact (((Txn.Same.change _ _).symm).pt W.same_change_id p).trans (Txn.pt_id p)

lemma moreX_trans_pt (k : g.Over) (l : k.Over) (p : Pt (W.XG g w)) :
    (W.moreX g (k.trans l) w).pt p =
      (W.moreX (g.trans k) l w).pt ((W.moreX g k w).pt p) := by
  rw [moreX_trans]
  exact ((Txn.Same.change _ _).symm.pt (W.same_change_trans k l) p).trans (Txn.pt_trans ..)

variable {W} (x : W.Tray)

lemma Tray.moreSlot_id_pt (p : Pt (x.slotG g)) : (x.moreSlot g (.id _)).pt p = p := by
  rw [moreSlot_id]
  exact ((Txn.Same.change _ _).symm.pt W.same_change_id p).trans (Txn.pt_id p)

lemma Tray.moreSlot_trans_pt (k : g.Over) (l : k.Over) (p : Pt (x.slotG g)) :
    (x.moreSlot g (k.trans l)).pt p =
      (x.moreSlot (g.trans k) l).pt ((x.moreSlot g k).pt p) := by
  rw [moreSlot_trans]
  exact ((Txn.Same.change _ _).symm.pt (W.same_change_trans k l) p).trans (Txn.pt_trans ..)

end

namespace Step

variable {W} {V U : WX C} (s : W.Step V) (t : V.Step U)

lemma same_pull_refl (W : WX C) (g : Glaze) : Vec.SamePush ((refl W).pullIn g) (𝟭 _) :=
  .of_unit (refl_pullIn W g) .rfl

lemma same_obs_refl (W : WX C) (g : Glass C.R) :
    Vec.SamePush ((refl W).obsG g) (𝟭 _) :=
  (same_pull_refl W _).change.trans (.change_id _)

lemma same_pull_trans (g : Glaze) :
    Vec.SamePush ((s.trans t).pullIn g) (s.pullIn g ⋙ t.pullIn g) :=
  .of_unit (s.trans_pullIn t g) .rfl

lemma same_obs_trans (g : Glass C.R) :
    Vec.SamePush ((s.trans t).obsG g) (s.obsG g ⋙ t.obsG g) :=
  (s.same_pull_trans t _).change.trans (.change_comp _ _)

lemma same_pull_more {g : Glaze} (k : g.Chg) :
    Vec.SamePush (s.pullIn g ⋙ k.pushVP V) (k.pushVP W ⋙ s.pullIn k.toGlaze) :=
  .of_unit (s.pullIn_pushVP k) .rfl

variable (g : Glass C.R)

lemma same_obs_more (k : g.Over) :
    Vec.SamePush (s.obsG g ⋙ k.change V) (k.change W ⋙ s.obsG (g.trans k)) :=
  (Vec.SamePush.change_comp _ _).symm.trans
    ((s.same_pull_more k).change.trans (.change_comp _ _))

section
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

lemma pt_refl (hx : W.Valid x) (p : Pt (W.XG g x)) :
    ((refl W).txnToG g hx (refl_word x)).pt p = p :=
  ((same_txnToG_refl g hx).pt (same_obs_refl W g) p).trans (Txn.pt_id p)

lemma pt_trans (hx : W.Valid x) (hy : V.Valid y)
    (a : s.word x = y) (b : t.word y = z) (p : Pt (W.XG g x)) :
    ((s.trans t).txnToG g hx (show _ = z by rw [trans_word,a,b])).pt p =
      (t.txnToG g hy b).pt ((s.txnToG g hx a).pt p) :=
  ((s.same_txnToG_trans g t hx hy a b).pt (s.same_obs_trans t g) p).trans (Txn.pt_trans ..)

lemma pt_more (k : g.Over) (hx : W.Valid x) (a : s.word x = y) (p : Pt (W.XG g x)) :
    (s.txnToG (g.trans k) hx a).pt ((W.moreX g k x).pt p) =
      (V.moreX g k y).pt ((s.txnToG g hx a).pt p) :=
  (Txn.pt_trans ..).symm.trans
    (((s.same_txnToG_more g k hx a).pt (s.same_obs_more g k) p).symm.trans (Txn.pt_trans ..))

end

variable {g} {x : W.Tray} {y : V.Tray} {z : U.Tray}

lemma pt_slot_refl (hx : x.BlankG g) (p : Pt (x.slotG g)) :
    ((refl W).slotTxnG hx hx (.refl x)).pt p = p :=
  ((same_slotTxnG_refl hx).pt (same_obs_refl W g) p).trans (Txn.pt_id p)

lemma pt_slot_trans (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (a : s.MatchTray x y) (b : t.MatchTray y z) (p : Pt (x.slotG g)) :
    ((s.trans t).slotTxnG hx hz (a.trans b)).pt p =
      (t.slotTxnG hy hz b).pt ((s.slotTxnG hx hy a).pt p) :=
  ((s.same_slotTxnG_trans t hx hy hz a b).pt (s.same_obs_trans t g) p).trans (Txn.pt_trans ..)

lemma pt_slot_more (k : g.Over) (hx : x.BlankG g) (hy : y.BlankG g)
    (a : s.MatchTray x y) (p : Pt (x.slotG g)) :
    (s.slotTxnG (hx.more k) (hy.more k) a).pt ((x.moreSlot g k).pt p) =
      (y.moreSlot g k).pt ((s.slotTxnG hx hy a).pt p) :=
  (Txn.pt_trans ..).symm.trans
    (((s.same_slotTxnG_more k hx hy a).pt (s.same_obs_more g k) p).symm.trans (Txn.pt_trans ..))

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
