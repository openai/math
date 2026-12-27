module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzSpot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage

/-!

# Bilinear polarization on a pair of legs

At light budgets. Given primary X on the first leg, Y on the second,
carry X to the second (with Y as backdrop), then apply a coefficient
tensor operation at that cutoff.
See `Waltz.wpMatrix`.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Bead

variable {C : Context} {W : WX C}
variable (w : W.Waltz) (X Y Z : Primary)
local notation "AQ" => Glass.rat C.R

abbrev backdrop : W.Rear :=
  .withBg _ (W.voice_ok Y w.b.y w.b.c w.l)

abbrev joint := W.shelf w.ps ((w.backdrop Y).voice X w.a.y w.a.c)

abbrev ledge := W.shelf w.ps ((w.backdrop Y).voice X w.b.y w.b.c)

lemma joint_blank : (w.joint X Y).BlankG AQ :=
  w.tagL.blank ((w.backdrop Y).voice_ok X _ _ w.l)

lemma ledge_blank : (w.ledge X Y).BlankG AQ :=
  w.tagR.blank ((w.backdrop Y).voice_ok X _ _ w.l)

abbrev wJ : w.a.L.QWeft w.b.L AQ (w.a.tray X) (w.b.tray Y) (w.joint X Y) :=
  ⟨.pure w.apart (w.a.blank X).valid (w.b.blank Y).valid,
   w.a.blank X, w.b.blank Y, w.joint_blank X Y, fun _ => List.mem_append⟩

abbrev both := (w.a.player X).pair (w.b.player Y) (w.wJ X Y)

variable (j : w.Ticket X) (f : X.obj.tensor Y.obj ⟶ Z.obj)

abbrev wOp : ∀ i, WOp ((w.ledge X Y).w i) ((w.dst Z).w i) :=
  fun _ => WOp.polar X Y Z w.b.y w.b.c f

abbrev wpEval (g : Glass C.R) : (w.ledge X Y).slotG g ⟶ (w.dst Z).slotG g :=
  (W.runG g w.ps 0 (w.wOp X Y Z f)).nat

def wp : (w.joint X Y).slotG AQ ⟶ (w.dst Z).slotG AQ :=
  j.move (w.backdrop Y) ≫ w.wpEval X Y Z f AQ

def wpVP : w.tx.obj (w.a.D X) (w.b.D Y) ⟶ w.tx.obj w.a.S (w.b.D Z) :=
  (w.both X Y).ink (w.right Z) (w.wp X Y Z j f)

abbrev wpMatrix (i : W.α) :
    Matrix
      (((w.a.bead i).S w.a.n).shape * ((w.b.bead i).D Z w.b.n).shape : Log.Shape)
      (((w.a.bead i).D X w.a.n).shape * ((w.b.bead i).D Y w.b.n).shape : Log.Shape)
      C.R.W.AQ :=
  page i (w.wpVP X Y Z j f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
