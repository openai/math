module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Turns
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Words
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagLift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ExactFee

/-! Word action in the tilted geometry. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "R" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c q a b l s : ℝ} {w w' : Wave D I}
local notation "L" => Active.wl (Wires.Running.active (Cloud.R E))
variable {X Y Z : B.N} {n : ℕ}

def act (c : ℝ) (w : Wave D I) (a : ℝ) (f : G.Expr n X Y) :=
  rise ((k.A c a).extBy (F X)) ((k.A c a).extBy (F Y)) 0 (plain S w a f)

lemma rAct (hw : High w c) (ha : 0 < a) (f : G.Expr n X Y) :
    Raised ((k.A c a).extBy (F X)) ((k.A c a).extBy (F Y)) 0
      (plain S w a f) (k.act c w a f) :=
  ((k.flag hw ha).wr (F X)).jet ((k.flag hw ha).wr (F Y)) (fun b => plain S w b f)
    (fun _ hl e => plain_cut k.h hl e f)

lemma cut_act (hw : High w c) (hb : 0 < b) (ha : b ≤ a) (f : G.Expr n X Y) :
    R (k.cut c w a b) (F X) ≫ₐ k.act c w b f =
      k.act c w a f ≫ₐ R (k.cut c w a b) (F Y) :=
  (((k.rCut hw hb ha).wr _).seq (k.rAct hw hb f)).compare
    ((k.rAct hw (hb.trans_le ha) f).seq ((k.rCut hw hb ha).wr _))
    rfl (plain_cut k.h hb ha f)

lemma ins_act (hw : High w c) (hb : 0 < b) (ha : b < a) (f : G.Expr n X Y) :
    R (k.ins c w b a) (F X) ≫ₐ k.act c w a f =
      k.act c w b f ≫ₐ R (k.ins c w b a) (F Y) :=
  (((k.rIns hw hb ha).wr _).seq (k.rAct hw (hb.trans ha) f)).compare
    ((k.rAct hw hb f).seq ((k.rIns hw hb ha).wr _))
    (add_comm ..) (plain_ins k.h hb ha f)

lemma rad_act (hw : High w c) (hs : 0 ≤ s) (ha : 0 < a) (f : G.Expr n X Y) :
    R (k.rad c w s a) (F X) ≫ₐ k.act c w a f =
      k.act c w a f ≫ₐ R (k.rad c w s a) (F Y) :=
  (((k.rRad hw hs ha).wr _).seq (k.rAct hw ha f)).compare
    ((k.rAct hw ha f).seq ((k.rRad hw hs ha).wr _))
    (add_comm ..) (plain_rad k.h hs ha f)

lemma cross_act (hw : High w c) (hv : High w' c) (e : w.Close w' q)
    (hb : 0 < b) (ha : b ≤ a) {d} (cap : d ≤ (q-c)*(a-b)) (f : G.Expr n X Y) :
    K (R (k.cut c w' a b) (F X) ≫ₐ k.act c w' b f) d =
      K (k.act c w a f ≫ₐ R (k.cut c w' a b) (F Y)) d := by
  apply at_cap ha cap
  intro hq
  have ha0 := hb.trans_le ha
  have r := (((k.rCut hv hb ha).wr _).seq (k.rAct hv hb f)).sub
    ((k.rAct hw ha0 f).seq ((k.rCut hv hb ha).wr _))
  rw [add_zero] at r
  rw [← add_zero ((q-c)*(a-b))]
  exact ((k.flag hv ha0).wr (F X)).cross_error ((k.flag hv hb).wr (F Y))
    hq ha (fun l => plain S w' l f) (plain S w a f)
    (fun _ hl h => plain_cut k.h hl h f)
    (fun _ hl h => plain_cross k.h e hl h f) r

lemma act_const (hw : High w c) (ha : 0 < a) (f : B.W.Mat X Y) (n : ℕ) :
    k.act c w a (.const (n:=n) f) = L (S.T a) ((U.bdiag B).mat f) := by
  apply (k.rAct hw ha _).uniq
  rw [plain, raised_zero]
  exact (k.A c a).pg.commute_all _

lemma act_add (hw : High w c) (ha : 0 < a) (f g : G.Expr n X Y) :
    k.act c w a (f.add g) = k.act c w a f + k.act c w a g :=
  (k.rAct hw ha _).compare ((k.rAct hw ha f).add (k.rAct hw ha g))
    rfl (by rw [plain])

lemma act_seq (hw : High w c) (ha : 0 < a) (f : G.Expr n X Y) (g : G.Expr n Y Z) :
    k.act c w a (f.seq g) = k.act c w a f ≫ₐ k.act c w a g :=
  (k.rAct hw ha _).compare ((k.rAct hw ha f).seq (k.rAct hw ha g))
    (add_zero _).symm (by rw [plain])

lemma act_lift (hw : High w c) (ha : 0 < a) {m} (e : n ≤ m) (f : G.Expr n X Y) :
    k.act c w a (f.lift e) = k.act c w a f :=
  (k.rAct hw ha _).compare (k.rAct hw ha f) rfl (plain_lift k.h ha e f)

lemma act_move (hw : High w c) (ha : 0 < a) (m : B.S.Move) (f : G.Expr n X Y) :
    k.act c w a (f.move m) = (E).R.stored.move (U.cls fun _ => m) (k.act c w a f) :=
  (k.rAct hw ha _).compare ((k.rAct hw ha f).move _) rfl (plain_move k.h ha m f)

lemma act_wr (hw : High w c) (ha : 0 < a) (f : G.Expr n X Y) (Z : B.N) :
    k.act c w a (f.wr Z) = bind (k.act c w a f) (F Z) := by
  apply (k.rAct hw ha _).uniq
  rw [plain, raised_zero]
  change R (k.A c a).g (F X ⊗ₒ F Z) ≫ₐ _ =
    bind (plain S w a f) (F Z) ≫ₐ R (k.A c a).g (F Y ⊗ₒ F Z)
  rw [inside_bind, inside_bind, bind_seq, bind_seq]
  exact congrArg (bind · _) (raised_zero.mp (k.rAct hw ha f))

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
