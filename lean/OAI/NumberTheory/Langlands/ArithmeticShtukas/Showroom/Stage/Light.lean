module

public import OAI.NumberTheory.Langlands.AF.AFGraph

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Backstage
public import OAI.NumberTheory.Langlands.Low.Flame.Light
public import OAI.NumberTheory.Langlands.DoorCenter
import OAI.NumberTheory.Langlands.Low.Opposite

/-! # Returning to a candle -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage

open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central] {R : Stage B}

namespace Bright

variable (h : R.Bright) {d : ℝ}

def link (hd : 0 < d) : Link (port R.F hd) (B.R.port hd) (B.R.controller d) where
  e := {
    app u := R.door.cut hd u
    app_top := (R.door.top hd _).cut
    app_bot := (R.door.bot hd _).cut
    app_sup u v := (R.door.sup (h.full hd u).pair (h.full hd v).pair).cut
    app_inf u v := (R.door.inf (h.full hd u).pair (h.full hd v).pair).cut
    app_map f u := (R.door.push f (h.full hd u).pair).cut
    app_pre f u := (R.door.pull f (h.full hd u).pair).cut
    app_cyl Y _ u := (R.door.cyl Y (h.full hd u).pair).cut
    rk_app u := congrArg (· / d) (R.door.size (h.full hd u).pair) }
  free u := (h.full hd u).pair.free
  replica p := h.replica hd p


def candle : Candle B R.F where
  link := h.link
  down_push hc le u := (R.door.down_push hc le (h.full _ u).pair).cut
  down_pull hc le u := (R.door.down_pull le (h.full hc u).pair).cut
  map_tau hd s X :=
    (B.W.eval _).graphSb_inj.mp (((h.link hd).e.graph _).symm.trans (R.door.tau_graph hd s X).cut)
  product hd _ _ _ f u v hf :=
    (R.door.product f (by rw [hf]; exact (h.full hd u).pair)
      (h.full hd v).pair (h.full hd _).pair).cut.symm

end Bright

lemma Back.bright (k : R.Back) (h : R.Bright) : k.minus.Bright where
  full := k.full h.full
  replica hd _ p _ _ m := by
    obtain ⟨u,t⟩ := h.candle.op.door_replica hd p m
    rw [h.candle.op.door_cut] at t
    refine ⟨u,?_⟩
    suffices k.minus.door.Pair hd u (h.candle.op.cut hd u) by rw [this.cut]; exact t
    erw [← Sb.op_unop u,h.candle.op_cut,k.pair]
    exact (h.full hd _).pair

@[instance_reducible] def center (R : Stage B) : Stage B.center :=
  { R with F := _, door := R.door.center }

lemma Bright.center (h : R.Bright) : R.center.Bright where
  full hd X u := h.full hd (X := B.decenter X) u
  replica hd X p _ _ m := by
    rw [B.center_move,B.center_move]
    exact h.replica hd (X := B.decenter X) p m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
