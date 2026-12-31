module

public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.Port.PortObserve
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.MarkerSide
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Joint rectangle identity for the gauge

In a World, join rectangles of active FF slots and landed register cuts.
The gauge of the result is computed in the spindle bundle tensored
with the register bundle. Indeed that product bundle itself lands,
via a joint port into a large word.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerLanding

open ArithmeticIntersections Packet Port

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  {X Y : Word} {D U : R.Bundle}

private theorem rect_cyl (x : D.Cut) (y : U.Cut)
    (l : BPort D (D.tensor U)) (hl : l = .inl ..)
    (k : BPort U (D.tensor U)) (hk : k = .inr ..) :
    x.tensor y = l.cut x ⊓ k.cut y := by
  erw [← R.genTensor_rect (X := D.inB) (Y := U.inB) x y, ← genTensor_cut, ← genTensor_cut,
    hl, hk, TensorPP.port_inl, TensorPP.port_inr]
  rfl

private theorem put_pair (v : M.Valid) (e : X.Placement) (f : Y.Placement) (d)
    (i : BPort D (W.obj X)) (j : BPort U (W.obj Y)) (x : D.Cut) (y : U.Cut)
    (b : BPort (D.tensor U) (W.obj (X.pair Y))) (hb : b = i.tensor j) :
    M.putCut (e.pair f d) (b.cut (x.tensor y)) =
      M.putCut e (i.cut x) ⊓ M.putCut f (j.cut y) := by
  let l : BPort D (D.tensor U) := .inl D.inB U.inB
  let k : BPort U (D.tensor U) := .inr D.inB U.inB
  have hl : l.trans b = i.trans (W.port (Word.inl X Y)) := by
    rw [hb, show W.port (Word.inl X Y) = .inl .. from Ctx.Emb.port_inl W.label _ _]
    exact inl_trans_tensor i j
  have hk : k.trans b = j.trans (W.port (Word.inr X Y)) := by
    rw [hb, show W.port (Word.inr X Y) = .inr .. from Ctx.Emb.port_inr W.label _ _]
    exact inr_trans_tensor i j
  erw [rect_cyl x y l rfl k rfl, cut_inf b, M.putCut_inf,
    ← cut_trans l b, ← cut_trans k b, hl, hk, cut_trans, cut_trans,
    v.putCut_port, v.putCut_port]
  rfl

variable [R.Ambient] [Port.Observe] {g : M.space.Gauge}

private theorem exists_embed (v : M.Valid) (h : M.Realizes g)
    (e : X.Placement) (i : BPort D (W.obj X)) (hd : 0 < D.rank) (hn : D.Neutral) :
    ∃ f : RankHom D.Cut (M.space.pred Mat.one),
      f.scale = 1 / D.rank ∧
      (∀ x, ENNReal.ofReal D.rank * g (f x) = D.height x) ∧
      ∀ x, f x = M.putCut e (i.cut x) := by
  have hx : (W.obj X).Neutral :=
    W.eval_induction (P := fun B => B.Neutral)
      Arith.NeutralTensor.unit W.neutral Arith.NeutralTensor.tensor _
  let f : RankHom D.Cut (M.space.pred Mat.one) := {
    toFun := fun x => M.putCut e (i.cut x)
    map_top' := by rw [cut_top,M.putCut_top]
    map_bot' := by rw [cut_bot,M.putCut_bot]
    map_sup' := fun _ _ => by rw [cut_sup,M.putCut_sup]
    map_inf' := fun _ _ => by rw [cut_inf,M.putCut_inf]
    scale := 1 / D.rank
    scale_nonneg := (one_div_pos.mpr hd).le
    rk_apply' := fun x => by
      change M.space.len _ = _
      rw [v.len_putCut, i.rank_cut hd, v.rank_obj]
      rfl
  }
  refine ⟨f,rfl,fun x => ?_, fun _ => rfl⟩
  change _ * g (M.putCut e (i.cut x)) = _
  rw [h.gauge_putCut, i.height_cut hn hx (W.pos_obj _), v.rank_obj,
    ← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_one_div_cancel hd.ne', ENNReal.ofReal_one, one_mul]


theorem exists_joint (m : MarkerLanding r M) (h : M.Realizes g)
    (e : X.Placement) (i : BPort D (W.obj X)) (hd : 0 < D.rank) (hn : D.Neutral)
    {A : Lab finiteKit} (p : Mark.Place A) (d : Disjoint e.range p.wires) :
    ∃ (f : RankHom (D.tensor (r.bundle A)).Cut (M.space.pred Mat.one))
      (l : BPort (M.m.bundle (D.tensor (r.bundle A))) M.hub),
      f.scale = 1 / D.rank ∧
      (∀ x, ENNReal.ofReal D.rank * g (f x) = (D.tensor (r.bundle A)).height x) ∧
      (∀ (x : D.Cut) (y : (r.bundle A).Cut),
        f (x.tensor y) = M.putCut e (i.cut x) ⊓ m.putCut p y) ∧
      ((inr D.inB (r.bundle A).inB).map M.m.bundleT).trans l = m.land p ∧
      ∀ x, M.repCut (f x) = l.cut (M.m.g.sub x) := by
  have hr : (D.tensor (r.bundle A)).rank = D.rank :=
    (show _ = D.rank * (r.bundle A).rank from R.rank_tensor ..).trans (by rw [r.rank_bundle, mul_one])
  obtain ⟨Y,u,hu,du⟩ := p.cover_disjoint e.local_range d.symm
  let b : BPort (D.tensor (r.bundle A)) (W.obj (X.pair Y)) := i.tensor (m.raw p u hu)
  rw [← hr]
  obtain ⟨f,hf,hg,w⟩ := exists_embed m.valid h (e.pair u du.symm) b
    (by rwa [hr]) (hn.tensor (r.neutral_bundle A))
  refine ⟨f,(b.map M.m.bundleT).trans (M.land (e.pair u du.symm)),hf,hg,?_,?_,?_⟩
  · intro x y
    rw [w, ← m.putCut_raw p u hu]
    exact put_pair m.valid e u du.symm i (m.raw p u hu) x y b rfl
  · have hb : (inr D.inB (r.bundle A).inB).trans b =
        (m.raw p u hu).trans (W.port (Word.inr X Y)) := by
      rw [show W.port (Word.inr X Y) = .inr .. from Ctx.Emb.port_inr W.label _ _]
      exact inr_trans_tensor i (m.raw p u hu)
    rw [← trans_assoc, ← map_trans, hb, map_trans, trans_assoc, ← m.valid.land_pull]
    exact m.land_raw p u hu
  · intro x
    erw [w, ← arrayPP_cut]
    unfold Mega.repCut Mega.putCut
    erw [m.valid.rep_put, M.m.arrayPP_port, ← arrayPP_trans, arrayPP_cut, M.m.arrayPP_one]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.MarkerLanding

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)
  [HaveMarker]
  (ha : W.Aligned) (hs : s.spindle.toShaft.Valid 1)
  (P : Pack) {A : Lab finiteKit} (p : Mark.Place A)

/-- Joint register/spindle placement. -/
structure Plate where
  put : RankHom ((s.spindle.X P.size).tensor (s.regs.bundle A)).Cut
    (W.mega.space.pred Mat.one)
  land : BPort (W.mega.m.bundle ((s.spindle.X P.size).tensor (s.regs.bundle A))) W.mega.hub
  scale : put.scale = 1 / P.size
  height (x) : ENNReal.ofReal P.size * W.stage.gauge 0 (put x) =
    ((s.spindle.X P.size).tensor (s.regs.bundle A)).height x
  tensor (x : (s.spindle.X P.size).Cut) (y : (s.regs.bundle A).Cut) :
    put (x.tensor y) = W.mega.putCut P.wire.place ((W.ff P.level).cut x) ⊓ W.marker.putCut p y
  right : ((Port.inr (s.spindle.X P.size).inB (s.regs.bundle A).inB).map
    W.mega.m.bundleT).trans land = W.marker.land p
  rep_put (x) : W.mega.repCut (put x) = land.cut (W.mega.m.g.sub x)

namespace Plate

variable {W P p} (t : W.Plate P p)

theorem slot_put (ha : W.Aligned) (a : Profile (C.A k)) (y : (s.regs.bundle A).Cut) :
    t.put ((s.spindle.slot P.size (C.F k) a).tensor y) =
      W.stage.slot P (.single 0 (a.pull (C.label k))) ⊓ W.marker.putCut p y := by
  rw [← ha.active_ff]
  exact t.tensor _ y

theorem slot_iSup [E.R.Ambient] (ha : W.Aligned) {ι : Sort*}
    (a : ι → Profile (C.A k)) (y : ι → (s.regs.bundle A).Cut) :
    t.put (⨆ i, (s.spindle.slot P.size (C.F k) (a i)).tensor (y i)) =
      ⨆ i, W.stage.slot P (.single 0 ((a i).pull (C.label k))) ⊓ W.marker.putCut p (y i) := by
  rw [t.put.map_iSup]
  exact iSup_congr (fun i => t.slot_put ha (a i) (y i))

end Plate

variable [E.R.Ambient] [Port.Observe]
include hs

private theorem exists_plate : Nonempty (W.Plate P p) := by
  have d : Disjoint P.wire.place.range p.wires := by
    rw [Wire.range_place, Set.disjoint_singleton_left]
    intro h
    obtain ⟨n,hn⟩ := p.marker _ h
    cases hn
  have V := hs.node P.size_pos.le
  have hr : (s.spindle.X P.size).rank = P.size := V.rank.trans (one_mul _)
  obtain ⟨f,l,hf,hg,w,right,rep⟩ :=
    W.marker.exists_joint (D := s.spindle.X P.size) W.full.realizes
      P.wire.place (W.ff P.level) (P.size_pos.trans_eq hr.symm) V.neutral p d
  rw [hr] at hf hg
  exact ⟨⟨f,l,hf,hg,w,right,rep⟩⟩

noncomputable def plate : W.Plate P p := Classical.choice (exists_plate W hs P p)

include ha

theorem gauge_rect {ι : Sort*} (a : ι → Profile (C.A k)) (y : ι → (s.regs.bundle A).Cut) :
    ENNReal.ofReal P.size * W.stage.gauge 0
      (⨆ i, W.stage.slot P (.single 0 ((a i).pull (C.label k))) ⊓ W.marker.putCut p (y i)) =
    ((s.spindle.X P.size).tensor (s.regs.bundle A)).height
      (⨆ i, (s.spindle.slot P.size (C.F k) (a i)).tensor (y i)) := by
  rw [← (W.plate hs P p).slot_iSup ha a y, Plate.height]

end OAI.NumberTheory.Langlands.BlochKato.World
