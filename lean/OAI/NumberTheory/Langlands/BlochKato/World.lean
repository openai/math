module

public import OAI.NumberTheory.Langlands.BlochKato.Landing
public import OAI.NumberTheory.Langlands.BlochKato.Fresh

/-!
# Gates in a World

Instances use data from `W` (not determined in general just by
`W.mega.space`; keep `W` abstract).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)
  [HaveMarker]

def marker : MarkerBridge s.regs W.mega :=
  W.mooring.bridge W.mega

instance gated : Square.Gated W.mega.space := W.marker.gated

def freshActuator : Actuator W.fresh.space :=
  W.marker.constActuator _ W.full.realizes

instance freshGated : Square.Gated W.fresh.space :=
  W.marker.constGated _ W.full.realizes

variable (c : Circuit) {a : Mat}

theorem smul_space (x : W.mega.space.pred a) :
    c • x = W.marker.actuator.act c x := rfl

theorem smul_fresh (x : W.fresh.space.pred a) :
    c • x = W.freshActuator.act c x := rfl

@[simp] theorem fresh_emb_circuit (x : W.fresh.space.pred a) :
    W.fresh.emb (c • x) = c • W.fresh.emb x :=
  W.marker.emb_act_constActuator _ W.full.realizes c x

theorem exact_freshActuator : W.freshActuator.Exact :=
  W.marker.exactConst _ W.full.realizes

@[simp] theorem gauge_circuit (x : W.mega.space.pred a) :
    W.stage.gauge 0 (c • x) = W.stage.gauge 0 x :=
  W.marker.actuator.gauge_act (W.marker.flat W.full.realizes) c x

@[simp] theorem map_freshActuator :
    W.freshActuator.map W.fresh.emb = W.marker.actuator :=
  W.marker.actuator.map_const _

theorem gauge_marker [E.R.Ambient] {A : Lab finiteKit} (p : Mark.Place A) (x : (s.regs.bundle A).Cut) :
    W.stage.gauge 0 (W.marker.putCut p x) = (s.regs.bundle A).height x :=
  W.marker.gauge_putCut W.full.realizes p x

theorem rep_circuit (x : W.mega.space.pred a) :
    W.mega.rep (c • x) = (Port.ofIso (W.marker.gate c)).arrayPP (W.mega.rep x) :=
  W.marker.rep_act c x

theorem repCut_circuit (x : W.mega.space.pred Mat.one) :
    W.mega.repCut (c • x) = (Port.ofIso (W.marker.gate c)).cut (W.mega.repCut x) :=
  W.marker.repCut_act c x

end OAI.NumberTheory.Langlands.BlochKato.World
