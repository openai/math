module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

/-!
# The active window ultralimit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}

abbrev roomSys (s : Site M P) {d : ℝ} (hd : 0 < d) :=
  ((s.room.R.port hd).pull s.route).sys

abbrev roomBus (s : Site M P) {d : ℝ} (hd : 0 < d) (X) :
    Storage s.room.S ((roomSys s hd).pred X) :=
  (s.room.R.controller d).storage (s.route X)

variable [Serre.Available.{0}] [Brew]
variable (b : Breeze M P)
variable {d : ℝ} (hd : 0 < d)

abbrev port : Porthole (b.route.toAF.seq (b.field.W.eval d)) :=
  (b.field.R.port hd).pull b.route

abbrev bus (hd : 0 < d) (X) : Storage b.field.S ((b.port hd).sys.pred X) :=
  (b.field.R.controller d).storage (b.route X)

local notation "pi" => b.U.pass b.rooms

theorem fieldPush {X Y : b.field.N} (f : Mor X Y) (p : b.U.RawCut b.rooms d X) :
    b.U.bsub b.rooms d Y
      (fun i => (((b.rooms i).W.eval d).map ((pi i).map f)).push (p i)) =
    ((b.field.W.eval d).map f).push (b.U.bsub b.rooms d X p) :=
  b.U.bsub_push b.rooms d d X Y
    (fun i => ((b.rooms i).W.eval d).map ((pi i).map f)) p

theorem fieldPull {X Y : b.field.N} (f : Mor X Y) (p : b.U.RawCut b.rooms d Y) :
    b.U.bsub b.rooms d X
      (fun i => (((b.rooms i).W.eval d).map ((pi i).map f)).pull (p i)) =
    ((b.field.W.eval d).map f).pull (b.U.bsub b.rooms d Y p) :=
  b.U.bsub_pull b.rooms d d X Y
    (fun i => ((b.rooms i).W.eval d).map ((pi i).map f)) p

def lounge : WireSys.UL b.U (fun i => roomSys (b.site i) hd) (b.port hd).sys where
  cls {X} := b.U.bsub _ _ (b.route X)
  surj {X} := b.U.bsub_surjective _ _ (b.route X)
  tendsto_len {X} p := (b.U.bsub_len _ _ (b.route X) p).div_const d
  cls_top {X} := b.U.bsub_top _ _ (b.route X)
  cls_bot {X} := b.U.bsub_bot _ _ (b.route X)
  cls_sup {X} := b.U.bsub_sup _ _ (b.route X)
  cls_inf {X} := b.U.bsub_inf _ _ (b.route X)
  cls_map f := b.fieldPush (b.route.map f)
  cls_pre f := b.fieldPull (b.route.map f)
  cls_cyl Y X p :=
    (b.fieldPush (b.route.mul X Y).hom
      (fun i => (b.rooms i).R.cyl ((b.site i).route Y) (p i))).trans <|
    congrArg _ (b.U.bsub_cyl b.rooms d (b.route X) p (b.route Y))

theorem lounge_move (X) (m : ∀ i, (b.rooms i).S.Move)
    (p : ∀ i, (roomSys (b.site i) hd).pred X) :
    (b.bus hd X).move (b.U.cls m) ((b.lounge hd).cls p) =
      (b.lounge hd).cls (fun i => (roomBus (b.site i) hd X).move (m i) (p i)) :=
  (b.U.bsub_move b.rooms d (b.route X) p m).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
