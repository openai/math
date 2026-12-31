module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Metering
public import OAI.NumberTheory.Langlands.Shutters
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
public import OAI.NumberTheory.Langlands.PortLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
public import OAI.NumberTheory.Langlands.RankPP.Window.Compat.CompatBasic

/-!
# Building arithmetic word kits

Packages the word bundles and extends their heights and scheduled windows through
`Stabilize`. The recovered stabilized gauge is exact on the word bundles by
uniform lower semicontinuity across passive extensions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires

open Arith Arith.Bundle
open scoped Ac ENNReal

variable {R : Arith} (S : Wires R)
variable {X Y Z : Word} {m n : Mat}

def pairId (X Y : Word) :
    IsoA ((S.obj X).inB ⊗ₒ (S.obj Y).inB) (S.obj (X.pair Y)).inB :=
  .refl _

theorem port_refl (X : Word) : S.port X.refl = .refl _ :=
  Ctx.Emb.port_refl ..

theorem port_seq (f : X.Ar Y) (g : Y.Ar Z) :
    S.port (f.seq g) = (S.port f).trans (S.port g) :=
  Ctx.Emb.port_trans ..

theorem port_inl (X Y : Word) :
    S.port (X.inl Y) = packL (S.pairId X Y) :=
  Ctx.Emb.port_inl ..

theorem port_inr (X Y : Word) :
    S.port (X.inr Y) = packR (S.pairId X Y) := by
  apply (Ctx.Emb.port_inr ..).trans
  unfold packR pairId
  erw [IsoA.trans_refl]
  rfl

def kit : WordKit where
  sys X := (S.obj X).unitPP (S.pos_obj X)
  cyl f := (S.port f).arrayPP
  cyl_refl x := by rw [port_refl]; exact Port.arrayPP_refl ..
  cyl_seq {_ _ _} f g {_} x := by rw [port_seq]; exact Port.arrayPP_trans ..
  len_cyl {_ _} f {_} x := (S.port f).arrayLen_arrayPP (S.pos_obj _) x
  len_rect x y := by
    rw [port_inl, port_inr]
    exact packLen _ x y

theorem cyl_apply (f : X.Ar Y) :
    S.kit.cyl f = (S.port f).arrayPP := rfl

section Height
variable [Ambient R]

theorem neutral_eval (X : Ctx Tag) : (S.eval X).Neutral :=
  S.eval_induction R.neutral_unit S.neutral Neutral.tensor X

theorem neutral_obj (X : Word) : (S.obj X).Neutral :=
  S.neutral_eval _

variable [ChargeTensorAPI]

def fees : S.kit.Height where
  atWord X := (S.neutral_obj X).arrayHeight
  cyl_le {_ _} f {_} x :=
    le_of_eq (arrayMeter_port (S.neutral_obj _) (S.neutral_obj _) (S.pos_obj _) (S.pos_obj _) _ x)
  rect_le x y := by
    rw [cyl_apply, cyl_apply, port_inl, port_inr]
    exact le_of_eq (packMeter _ (S.neutral_obj _) (S.neutral_obj _)
      (S.pos_obj _) (S.pos_obj _) x y)
  corect_le x y := by
    rw [cyl_apply, cyl_apply, port_inl, port_inr]
    exact packMeter_co _ (S.neutral_obj _) (S.neutral_obj _) (S.neutral_obj _)
      (S.pos_obj _) (S.pos_obj _) x y

theorem gauge_exact (T : S.kit.Stabilization) (e : X.Placement)
    (x : (S.kit.sys X).pred m) :
    T.gauge S.fees (T.put e x) = S.fees X x := by
  refine le_antisymm (T.upper ..) (T.lower _ _ _ _ ?_)
  intro c hc
  obtain ⟨δ, hδ, h⟩ := arrayMeter_port_lsc (S.neutral_obj X) (S.pos_obj X) x c hc
  exact ⟨δ, hδ, fun {Y} f q d =>
    (h _ (S.neutral_obj Y) (S.pos_obj Y) (S.port f) q d).le⟩

end Height

variable [RankQuotients.{0}] [EvalRank]
variable {ι : Type} {D : Stations R ι} (f : D.Schedule) (d : ℝ)

def pane : S.kit.Window where
  atWord X := f.paneWindow d (S.obj X) (S.pos_obj X)
  scale := f.fee * max d 0
  scale_eq _ := rfl
  compat g := f.compat_paneWindow d (S.pos_obj _) (S.pos_obj _) (S.port g)

theorem pane_rect : (S.pane f d).Rect := by
  intro X Y m n x y
  rw [cyl_apply, cyl_apply, port_inl, port_inr]
  exact f.rect_paneWindow d (S.pos_obj _) _ x y

theorem pane_depth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (S.pane f a).Depth (S.pane f b) (S.pane f (a+b)) :=
  fun _ => f.depth_paneWindow (S.pos_obj _) ha hb

variable [Ambient R] [ChargeTensorAPI]

set_option backward.isDefEq.respectTransparency.types false in
theorem pays_pane {κ : Type} [Fintype κ] (F : κ → D.Schedule) (t : κ → ℝ)
    (h : Pairwise fun i j => (F i).Apart (F j)) :
    S.fees.Pays (fun _ => 1) (fun i => S.pane (F i) (t i)) := by
  intro X m x y
  let A := S.obj X
  simp only [one_mul]
  change A.arrayMeter (x ⊔ y) + A.arrayMeter (x ⊓ y)
    + ENNReal.ofReal (∑ i, ((F i).paneWindow (t i) A (S.pos_obj X)).bonus x y) ≤
      A.arrayMeter x + A.arrayMeter y
  simp only [arrayMeter, Stations.Schedule.bonus_paneWindow, ← Finset.sum_div,
    ENNReal.ofReal_div_of_pos (show 0 < A.rank from S.pos_obj X), ← ENNReal.add_div]
  exact ENNReal.div_le_div_right
    (Stations.Schedule.height_pays x y ((S.neutral_obj X).array m) F t h) _

/-- Produce the arithmetic outcome through stabilization. -/
def produce (T : S.kit.Stabilization) : Outcome S where
  space := T.space
  gauge := T.gauge S.fees
  put := T.put
  put_port := T.put_cyl
  smul_put := T.smul_put
  len_put := T.len_put
  gauge_put {_} e {_} p := S.gauge_exact T e p
  dense := T.dense
  recover p ε hε c hc := by
    obtain ⟨X, e, q, d, h⟩ := T.recover S.fees p ε hε c hc
    exact ⟨X, e, q, d, (T.upper ..).trans_lt h⟩
  band g b := T.window (S.pane g b)
  scale_band g b := T.scale_window (S.pane g b)
  gap_put {_ _} g b {_} e {_} p q :=
    ((T.window_compat (S.pane g b) e).gap p q).trans (g.gap_paneWindow b _ p q)
  rect g b := T.rect (S.pane_rect g b)
  depth {_ _} g {_ _} ha hb := T.depth (S.pane_depth g ha hb)
  complete g b := T.window_complete (S.pane g b)
  pays F t h := T.pays (S.pays_pane F t h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires
