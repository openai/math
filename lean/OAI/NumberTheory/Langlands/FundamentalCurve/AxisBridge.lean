module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.WrittenPitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.AxisLength
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Window pitch metrics on graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open ArithmeticIntersections Arith Shadow
open scoped Ac

private theorem short {C D : Ac} [Abel C] [Abel D] {F : AF C D} (h : F.RightExact)
    {X : C} (S : Sb X) : ShortExactA (F.sub S).incl (F.map S.proj) := by
  rw [h.sub_eq_ker_proj]
  exact ⟨(Sb.short _).monic, Mor.exact_ker _, h.map_epic S.short.epic⟩

section
variable {R : Arith} {v : R.Place} (e : v.Eval) (w : Watch R) [TraceKit R]

private theorem gap_trace {d : ℝ} (hw : w.read = e.atTrace d)
    {X : R.C} (S T : Sb X) :
    e.gap ((v.reduce (-d) 0).sub S) ((v.reduce (-d) 0).sub T) =
      gap (w.F.sub S) (w.F.sub T) := by
  have hf := v.reduce_rightExact (-d) 0
  have l := v.isLocal_reduce (-d) 0 X
  have lenEq (U) : e.len ((v.reduce (-d) 0) U) = len w.D (w.F U) := by
    rw [TraceKit.len_reduce, zero_sub, neg_neg]
    exact (congrFun hw U).symm
  have lenSub (A : Sb X) :
      e.len ((v.reduce (-d) 0).sub A).obj = rk (w.F.sub A) := by
    apply add_right_cancel (b := e.len (v.reduce (-d) 0 A.quot))
    rw [← e.len_exact l (short hf A), lenEq, lenEq]
    exact (len w.D).add (short w.rightExact A)
  rw [← e.subrank_gap l, Subrank.gap_eq, gap_eq, ← hf.sub_sup, ← w.rightExact.sub_sup,
    e.subrank_apply,e.subrank_apply,lenSub,lenSub]
end

variable {R : Arith} {v : R.Place} (e : v.Eval) [SlopeKit R] [Serre.Available.{0}]
  {A B : R.Bundle} {f g : Mor A.gen B.gen} {d : ℝ}

omit [Serre.Available] in
private theorem localized (w : Watch R) (hw : w.read = e.atTrace d)
    (hf : A.StrictAt B w.read f) (hg : A.StrictAt B w.read g) :
    e.gap (v.spRat (-d) 0 (A.bip B) f.graph) (v.spRat (-d) 0 (A.bip B) g.graph) =
      gap (w.sp A B f).graph (w.sp A B g).graph := by
  unfold Arith.Place.spRat
  rw [gap_trace e w hw, w.graph_sp hf, w.graph_sp hg, Mor.gap_gc,
    (w.F.bipIso ..).hom_monic.pull_push]
  rfl

def Canon (s : Specialization v) : Prop :=
  ∀ (a b) (A : R.Bundle) (X : A.Cut), A.Rational X → s.sp a b A X = v.spRat a b A X

theorem winDist_graph {s : Specialization v} (hs : Canon s)
    (hf : e.Strict A B f) (hg : e.Strict A B g) (hd : 0 < d) :
    e.winDist s (A.bip B) d f.graph g.graph = 2 * e.q A B (f-g) d := by
  obtain ⟨w,-,hw⟩ := e.exists_watch_trace hd.le
  have aux {f} (h : e.Strict A B f) : A.StrictAt B w.read f := hw.symm ▸ h.strictAt_trace d
  have sub : w.sp A B (f-g) = w.sp A B f - w.sp A B g := by
    rw [sub_eq_add_neg, w.sp_add (aux hf) (aux (Step.sneg hg)),
      w.sp_neg (aux hg), sub_eq_add_neg]
  have fs : e.Strict A B (f-g) := by
    rw [sub_eq_add_neg]; exact Step.sadd hf (Step.sneg hg)
  unfold Arith.Place.Eval.winDist Arith.Place.Eval.winGap
  erw [hs _ _ _ _ hf.rat, hs _ _ _ _ hg.rat,
    localized e w hw (aux hf) (aux hg), localized e w hw (aux hg) (aux hf), ← add_div]
  -- both gaps
  rw [gap_graph, gap_graph, ← neg_sub (w.sp A B f), Length.rk_neg, ← sub,
    ← Step.q_watch fs hd.le hw, ← two_mul]
  field_simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Standard ArithmeticIntersections Arith Shadow
open scoped Ac

theorem graphPitch (B : Base) [B.R.NeutralTensor] [B.R.SlopeKit] [B.R.Spot]
    [Serre.Available.{0}] (h : ∀ p, Canon (B.P.spec p)) :
    GraphPitch B where
  dist_le f g := (dist_graph (B.R.ng.map f) (B.R.ng.map g)).le
  win {_ _ _ _ p} e hf hg _ hd :=
    winDist_graph e (h p) (e.spot.strict_iff.mpr hf) (e.spot.strict_iff.mpr hg) hd

theorem reflect (B : Base) [B.R.NeutralTensor] [B.R.FormScales] :
    Reflect B := by
  intro X Y f hy
  have yp : 0 < (B.R.ofNG Y).rank :=
    lt_of_lt_of_eq hy ((len B.R.G).rk_aid _)
  exact (Rung.rat_wr (B.R.ofNG X) (B.R.ofNG X) (B.R.ofNG Y) f yp).mp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
