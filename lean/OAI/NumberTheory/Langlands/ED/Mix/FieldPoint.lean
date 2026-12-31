module

public import OAI.NumberTheory.Langlands.ED.Mix.FieldTest.FieldDisplay
public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
import OAI.NumberTheory.Langlands.ED.Mix.AmbientBobbin
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.RankedLimit

/-! # Field tests on point movers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands
open ArithmeticIntersections FundamentalCurve Arith Bobbin
open scoped Ac

variable {R : Arith} [R.NeutralTensor]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)} {c : Bool}

local notation "H" => D.sub.horiz c

structure PointLaw (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool) : Prop where
  valid : (D.sub.horiz c).Valid c
  law : D.TranslateLaw c

variable (w : PointLaw D c) (z : TimeGroup G)

include w in
theorem PointLaw.priced : Priced (viaMover D c z) 1 z.scale 0 where
  valid := (viaCoh ..).toValid
  rank X := by rw [one_mul]; exact ((H).realize.rank_eq _).trans (w.law.rank z X)
  affine X := ((H).realize.deg_eq _).trans (w.law.affine z X)

include w in
private theorem PointLaw.cut {X} (x : ((H).F.bundle X).Cut) :
    ((wind (D.translate c z)).seq (wind (H).realize.toBasedTMap)).cut x =
      D.eval z ((H).realize.cut x) := by
  obtain ⟨p,rfl⟩ := w.valid.full x
  erw [Link.cut_seq, wind_cut, wind_cut, w.law.lifts z, w.valid.realize_cut, w.valid.realize_cut]
  exact (D.eval_of_mem z p.2).symm

include w in
theorem PointLaw.shows (T : FieldTest (H).F R.nInclT) :
    T.Shows (viaMover D c z) (R.ofN T.C)
      (D.eval z ((H).realize.cut T.x)) (D.eval z ((H).realize.cut T.packed)) := by
  have h := T.shows ((wind (D.translate c z)).seq (wind (H).realize.toBasedTMap))
  erw [w.cut, w.cut, wire_ambient, Mor.aid_push] at h
  exact h

section

attribute [local instance] RankMetric.topologicalLattice
variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {X P Y : C}
  {Z : Type} [TopologicalSpace Z]

private theorem continuous_right (f : Z → Sb X) (h : Continuous f) (P : C) :
    Continuous (fun z => (tRight P).sub (f z)) := by
  have k : LipschitzWith ⟨len C P, (len C).nonneg P⟩ (fun x : Sb X => (tRight P).sub x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Sb.dist_eq, Sb.dist_eq]
      exact le_of_eq ((tRight_scales P).sbDist_mul x y)
  exact k.continuous.comp h

theorem continuous_fringe {x : Z → Sb X} (hx : Continuous x) (P Y : C) :
    Continuous (fun z => fringe (x z) P Y) :=
  continuous_right _ (continuous_right _ hx P) Y

theorem continuous_crosscut {x : Z → Sb X} {a : Z → Sb (X ⊗ₒ P)} (b : Sb (P ⊗ₒ Y))
    (hx : Continuous x) (ha : Continuous a) :
    Continuous (fun z => crosscut (x z) (a z) b) :=
  (continuous_right _ ha Y).inf ((continuous_fringe hx P Y).sup continuous_const)

end

include w in
theorem PointLaw.usc [TopologicalSpace G] [R.Coherent] (hc : D.IsContinuous)
    (X : Pool D c) :
    UpperSemicontinuous (fun z => (X.patch (viaMover D c z)).d) := by
  refine Forecast.usc_reduce w.priced X w.valid.generates fun T => ?_
  simp_rw [← fun z => (w.shows z T).degree]
  exact (Coherent.usc _).comp (continuous_crosscut T.b (hc.eval _) (hc.eval _))

end OAI.NumberTheory.Langlands.ED.Mix
