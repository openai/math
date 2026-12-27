module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.WPCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.StepPeer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough

/-!

# Polarization coherence implementation

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Bead

variable {C : Context} {W : WX C}
variable (w : W.Waltz) (X Y Z : Primary) (t : W.Reprise) (j : w.Ticket X)
variable (f : X.obj.tensor Y.obj ⟶ Z.obj)
local notation "AQ" => Glass.rat C.R
local notation "s" => t.step
local notation "v" => w.pull t

lemma pull_both : Match s (w.both X Y) ((v).both X Y) :=
  match_pair (w.a.link t) (w.b.link t) (w.a.match_player t X) (w.b.match_player t Y)
    (w.wJ X Y) ((v).wJ X Y) ⟨rfl, w.pull_perm t⟩
    (by rintro _ _ _ _ _ rfl rfl; rfl)

abbrev ledgeTxn :=
  (s).slotTxnG (w.ledge_blank X Y) ((v).ledge_blank X Y) ⟨rfl, w.pull_perm t⟩

lemma pull_wpMove :
    (w.pull_both X Y t).txn.NatRel (w.ledgeTxn X Y t)
      (j.move _) ((w.pull_ticket t j).move _) :=
  j.step_move_rear _ s (w.pull_perm t) (v).l (v).forest

lemma pull_wpEval :
    (w.ledgeTxn X Y t).NatRel (w.pull_right t Z).txn
      (w.wpEval X Y Z f AQ) ((v).wpEval X Y Z f AQ) := by
  have hw : W.station.Works .glob 0 (w.wOp X Y Z f) :=
    W.works_polar X Y Z w.b.y (fun _ => w.b.c) f w.l (Bound.Lin.const ..)
  have hv : t.wx.station.Works .glob 0 ((v).wOp X Y Z f) :=
    t.wx.works_polar X Y Z _ (fun _ => w.b.c) f (v).l (Bound.Lin.const ..)
  have m : (s).Matches [] [] (w.wOp X Y Z f) ((v).wOp X Y Z f) :=
    .of_glob hw.single hv.single (by intros; rfl)
  have ew := hw.has
  have ev := hv.has
  rw [Gate.cuts_glob] at ew ev
  exact (m.rel_runG ew ev (w.ledge_blank X Y) (w.dst_blank Z)
    ((v).ledge_blank X Y) ((v).dst_blank Z) ⟨rfl,w.pull_perm t⟩ ⟨rfl,w.pull_perm t⟩ (by simp)).nat

lemma pull_wpVP :
    (v).wpVP X Y Z (w.pull_ticket t j) f =
      ((s).pullG AQ).map (w.wpVP X Y Z j f) :=
  (w.pull_both X Y t).ink (w.pull_right t Z)
    ((w.pull_wpMove X Y t j).pasteComp (w.pull_wpEval X Y Z t f))

lemma pull_wpImpl (i : t.β) :
    (v).wpMatrix X Y Z (w.pull_ticket t j) f i =
      w.wpMatrix X Y Z j f (t.r i) := by
  rw [wpMatrix,pull_wpVP]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
