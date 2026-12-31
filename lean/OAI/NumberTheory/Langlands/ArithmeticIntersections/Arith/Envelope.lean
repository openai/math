module

public import OAI.NumberTheory.Langlands.FormsDance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormsSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.RelA.RelABasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Arithmetic mixed-kernel calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED Mix Division FundamentalCurve Forms
open scoped Ac

variable {k : Type} [Field k] [Division] [Algebra K0 k]
  {R : Arith} {s : k →+* R.k}

namespace Glint.Good

open Brief

variable {x y : Glint s} (hx : x.Good) (hy : y.Good) {V W : Width Unit}

/-- Joint station at an external tensor. -/
@[implicit_reducible] def stop (hx : x.Good) (hy : y.Good) (U V : Width Unit) :
    (x.duet y.toBrief).Station where
  B := (x.D U).tensor (y.D V)
  e := (x.e U).tensor (y.e V)
  rat := (hx.rat U).tensor (hy.rat V)

lemma duet_rank (x y : Glint s) :
    (x.duet y.toBrief).rank = x.rank * y.rank := Bundle.tens_rank ..

lemma leg_L (a : Arrow V W) (U) :
    (hx.stop hy V U).leg (hx.stop hy W U) ((x.xFrame y.toBrief).eval a) =
      x.eval a ▷ₐ (y.D U).gen := by
  change (x.e V).hom ⊗ₐ (y.e U).hom ≫ₐ
    (x.duet y.toBrief).hom (x.sndL y.toBrief _) ≫ₐ
    (x.e W).inv ⊗ₐ (y.e U).inv = _
  erw [duet_left, tMap_seq_tMap, tMap_seq_tMap, Mor.aid_seq, IsoA.hom_inv]
  rfl

lemma leg_R (a : Arrow V W) (U) :
    (hx.stop hy U V).leg (hx.stop hy U W) ((x.yFrame y.toBrief).eval a) =
      (x.D U).gen ◁ₐ y.eval a := by
  change (x.e U).hom ⊗ₐ (y.e V).hom ≫ₐ
    (x.duet y.toBrief).hom (x.sndR y.toBrief _) ≫ₐ
    (x.e U).inv ⊗ₐ (y.e W).inv = _
  erw [duet_right, tMap_seq_tMap, tMap_seq_tMap, Mor.aid_seq, IsoA.hom_inv]
  rfl

variable {neg} (t : Mix.Test neg)

omit [Division] in
private lemma relGraph {C D : Ac} [Abel C] [Abel D] (F : AF C D) {X Y : C} (f : Mor X Y) :
    F.relMap f.asRel = (F.map f).asRel := by
  rw [AF.relMap, RelA.sb_asRel, AF.sub_graph]
  exact RelA.ofSb_sb (F.map f).asRel

lemma first :
    t.first x.D y.D =
      ((hx.stop hy 0 0).mat (hx.stop hy four 0) (t.fc x.toBrief y.toBrief)).asRel := by
  rw [← Signal.Station.rel_mat]
  refine congrArg (relMatrix _ _) ?_
  funext a i
  rw [Test.fc, leg_L, hx.rel, relGraph]
  rfl

lemma second :
    t.second x.D y.D =
      ((hx.stop hy four 0).mat (hx.stop hy four four) (t.gc x.toBrief y.toBrief)).asRel := by
  rw [← Signal.Station.rel_mat]
  refine congrArg (relMatrix _ _) ?_
  funext j a
  rw [Test.gc, leg_R, hy.rel, relGraph]
  rfl

variable [Signal.Prices s]

abbrev deck (hx : x.Good) (hy : y.Good) := (duet_good hx.brief hy.brief).dais

lemma reach_L {a : Arrow V W} (h : x.Integral a) (U) :
    (x.xFrame y.toBrief).eval a ∈
      (hx.deck hy).reach (hx.stop hy V U).chart (hx.stop hy W U).chart := by
  rw [deck, Signal.Station.reach, leg_L]
  exact Bundle.Integral.tensor h (y.D U).integral_aid

lemma reach_R {a : Arrow V W} (h : y.Integral a) (U) :
    (x.yFrame y.toBrief).eval a ∈
      (hx.deck hy).reach (hx.stop hy U V).chart (hx.stop hy U W).chart := by
  rw [deck, Signal.Station.reach, leg_R]
  exact Bundle.Integral.tensor (x.D U).integral_aid h

lemma d_stop (V W) :
    (hx.deck hy).d (hx.stop hy V W).chart = x.slope V + y.slope W := by
  rw [deck, Signal.Station.chart, Signal.Good.d_pin, duet_rank,
    div_eq_iff (mul_ne_zero hx.pos.ne' hy.pos.ne')]
  change ((x.D V).tensor (y.D W)).deg = _
  rw [Bundle.tens_deg, hx.deg, hy.deg, D_rank, D_rank]
  ring

variable [Points k] [Points.HeightAPI k] [Points.FramesAPI k] [RateLaw s]
  [Framed.FlatProductLaw]

include hx hy in
theorem envelope (px : x.Pass t) (py : y.Pass t) : ForkData t x y := by
  obtain ⟨p,hp⟩ := dance hx.brief hy.brief
  have e := (hx.stop hy 0 0).envelope (hx.stop hy four 0) (hx.stop hy four four)
    (duet_good hx.brief hy.brief) (duet_wide hx.brief hy.brief)
    (pair_signed hx.brief hy.brief hp neg base)
    (pair_signed hx.brief hy.brief hp (!neg) (mixed neg))
    (pair_L hx.brief hy.brief 0)
    _ _ (t.factor_cost hp) (t.rows_fc _ _)
    (fun a i => hx.reach_L hy (px.f a i) 0) (fun j a => hx.reach_R hy (py.g j a) four)
    (t.kernel x.D y.D) (by rw [Test.kernel, hx.first hy, hx.second hy]; rfl)
  rw [duet_rank] at e
  obtain ⟨rk,d,hd,h₁,h₂⟩ := e
  refine ⟨rk,d,mul_pos hx.pos hy.pos,hd,?_⟩
  erw [hx.d_stop hy, hx.d_stop hy] at h₁
  erw [hx.d_stop hy] at h₂
  unfold slack
  constructor
  · linarith only [h₁, x.both_sum y.toBrief neg]
  · linarith only [h₂]

end Glint.Good

theorem forkLaw
    [Points k] [Points.HeightAPI k] [Points.FramesAPI k]
    [Framed.FlatProductLaw]
    (s : k →+* R.k) [Signal.Prices s] [RateLaw s] : ForkLaw s where
  fork hx hy := hx.envelope hy _
