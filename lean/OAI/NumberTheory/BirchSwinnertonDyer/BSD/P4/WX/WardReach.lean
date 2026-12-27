module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)} {w : W.α → Wrd W.I}

lemma Forest.holster (f : W.Forest true ps) (b : W.b.Bounded) : W.Holster ps :=
  ⟨fun _ hw => (W.loose_bounded (.clear _) b).slot hw f, b⟩

lemma Orderly.restr (k : W.Orderly qs) (r : W.station.Restr ps qs) (hw : W.Valid w) :
    QSlot.Restr (W.XG (.clear _) w) ps qs :=
  (k hw).restr r

lemma restr_more (g : Glass C.R) (k : g.Over)
    (r : QSlot.Restr (W.XG g w) ps qs) :
    QSlot.Restr (W.XG (g.trans k) w) ps qs := by
  rw [XG_trans]
  intro p hp
  exact ((r p hp).map ((Functor.whiskeringRight _ _ _).obj (Obj.change (k.pushVP W)))).of_iso
    (Sh.pushSlot (Obj.change (k.pushVP W)) _ _)

lemma Orderly.restrG (k : W.Orderly qs) (r : W.station.Restr ps qs) (hw : W.Valid w)
    (g : Glass C.R) :
    QSlot.Restr (W.XG g w) ps qs := by
  exact restr_more (.clear _) g (k.restr r hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
