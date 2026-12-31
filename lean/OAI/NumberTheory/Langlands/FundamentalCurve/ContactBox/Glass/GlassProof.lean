module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glass
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.LMS.RevalueAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.BTDual
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Stitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberPt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState

/-!
# Realizing glass from the chamber embedding
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac
open OrderDual

namespace Glass

open Geometry.Langlands

private lemma gap_flip {X : Type} [Lattice X] [Ranked X] (a b : Xᵒᵈ) :
    gap a b = gap (ofDual b) (ofDual a) :=
  gap_toDual (ofDual a) (ofDual b)

private lemma disp_flip {X : Type} [Lattice X] [Ranked X] [BT X] (a b : Xᵒᵈ) :
    displacement a b = displacement (ofDual b) (ofDual a) := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro t
  rw [callPayoff_displacement,gap_flip]
  exact (gap_shift_right ..)

section

variable {C : Ac.{0}} [Tensor C] [Rows C] (M : LMS C) {A B D : Row C} {d : ℝ}

private lemma disp_act (i : A.Iso B) (x y : M A) :
    displacement (M.act i x) (M.act i y) = displacement x y := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro
  rw [callPayoff_displacement,← M.act_shift,M.gap_act]

private abbrev room (h : 0 < d) (A : Row C) : Segment d where
  X := (M A)ᵒᵈ
  mass := by exact M.mass A
  o := toDual (0 : M A)
  pos := h

private def sew (h : 0 < d) (i : (A * B).Iso D) :
    (room M h A).Sewn (room M h B) (room M h D) where
  mul x y := toDual (M.act i (M.mul (ofDual x) (ofDual y)))
  e := by
    change toDual (M.act i (M.mul 0 0)) = _
    rw [M.mul_zero_zero,M.act_zero]
  add_left x x' y := congrArg toDual ((congrArg (M.act i)
    (M.mul_inf_left (ofDual x) (ofDual x') (ofDual y))).trans (M.act_inf ..))
  add_right x y y' := congrArg toDual ((congrArg (M.act i)
    (M.mul_inf_right (ofDual x) (ofDual y) (ofDual y'))).trans (M.act_inf ..))
  inf_left x x' y := congrArg toDual ((congrArg (M.act i)
    (M.mul_sup_left (ofDual x) (ofDual x') (ofDual y))).trans (M.act_sup ..))
  inf_right x y y' := congrArg toDual ((congrArg (M.act i)
    (M.mul_sup_right (ofDual x) (ofDual y) (ofDual y'))).trans (M.act_sup ..))
  shift_left x y a := congrArg toDual ((congrArg (M.act i)
    (M.shift_mul (ofDual x) (ofDual y) (-a))).trans (M.act_shift ..))
  shift_right x y a := congrArg toDual ((congrArg (M.act i)
    (M.mul_shift (ofDual x) (ofDual y) (-a))).trans (M.act_shift ..))
  gaps_left x x' y := by
    refine (gap_toDual (α := M D) _ _).trans ?_
    rw [M.gap_act,M.gap_mul_left]
    exact (gap_flip (X := M A) ..).symm
  gaps_right x y y' := by
    refine (gap_toDual (α := M D) _ _).trans ?_
    rw [M.gap_act,M.gap_mul_right]
    exact (gap_flip (X := M B) ..).symm

private lemma stitch (h : 0 < d) (i : (A * B).Iso D) (hc : M.Convolution) :
    (sew M h i).Stitch := by
  apply Segment.Sewn.Convolution.stitch
  intro x x' y y'
  refine (disp_flip (X := M D) _ _).trans ?_
  change displacement (M.act i (M.mul _ _)) (M.act i (M.mul _ _)) =
    (displacement (X := (M A)ᵒᵈ) x x').conv (displacement (X := (M B)ᵒᵈ) y y')
  rw [disp_act,hc,disp_flip (X := M A) x x',disp_flip (X := M B) y y']

private lemma bar_val (h : 0 < d) (A : Row C) (t) :
    ((room M h A).bar t).val =
      toDual (shift (0:M A) (max (-(max t 0)) (-d))) := by
  rcases le_total t 0 with h'|h'
  · rw [(room M h A).bar_bot h',max_eq_right h',neg_zero,
      max_eq_left (neg_nonpos.mpr h.le),shift_zero]; rfl
  rw [max_eq_left h']
  rcases le_total t d with g|g
  · rw [(room M h A).bar_val ⟨h',g⟩,max_eq_left (neg_le_neg g)]; rfl
  · rw [top_unique ((room M h A).bar_top.ge.trans ((room M h A).bar_mono g)),
      max_eq_right (neg_le_neg g)]; rfl

end

open ArithmeticIntersections Arith

section

variable {R : Arith} [RankQuotients.{0}] [LMS.RevalueAPI.{0}]
    {v : R.Place} (e : v.Eval) {d : ℝ} (h : 0 < d) (A : Row R.B)

private lemma pt_bot :
    toDual (e.chamberPt (-d) 0 A ⊤) = (room e.system h A).o := by
  rw [e.chamberPt_top,shift_zero]

private lemma pt_top :
    toDual (e.chamberPt (-d) 0 A ⊥) = (room e.system h A).line d := by
  rw [e.chamberPt_bot,min_eq_left (neg_nonpos.mpr h.le)]; rfl

private def view : BoundedLatticeHom (((e.chamber (-d) 0).pred A.obj)ᵒᵈ) (room e.system h A).W where
  toFun x :=
    { val := toDual (e.chamberPt _ _ A (ofDual x))
      lower := (pt_bot e h A).ge.trans ((e.chamberPt_le ..).mpr le_top)
      upper := le_trans ((e.chamberPt_le ..).mpr bot_le) (pt_top e h A).le }
  map_sup' x y := RankIcc.ext (congrArg toDual (e.chamberPt_inf _ _ _ (ofDual x) (ofDual y)))
  map_inf' x y := RankIcc.ext (congrArg toDual (e.chamberPt_sup _ _ _ (ofDual x) (ofDual y)))
  map_bot' := RankIcc.ext (pt_bot e h A)
  map_top' := RankIcc.ext (pt_top e h A)

private lemma mark_view (t) :
    view e h A (toDual (e.mark (-d) 0 t _)) = (room e.system h A).bar t := by
  apply RankIcc.ext
  rw [bar_val]
  have g := e.chamberPt_mark (-d) 0 A t
  rw [zero_sub,min_eq_left (neg_nonpos.mpr h.le)] at g
  exact congrArg (toDual (α := e.system A)) g

private lemma gaps_view (x y) :
    gap (view e h A (toDual x)) (view e h A (toDual y)) = gap y x / A.dim :=
  ((room e.system h A).gap_val ..).symm.trans
    ((gap_toDual (e.chamberPt _ _ A x) (e.chamberPt _ _ A y)).trans (e.gap_chamberPt _ _ A y x))

variable (B D : Row R.B) (i : (A * B).Iso D)

private lemma left (x : (e.chamber (-d) 0).pred A.obj) :
    view e h D (toDual ((e.chamber (-d) 0).map i.hom ((e.chamberTensor (-d) 0).cyl B.obj x))) ∈
      Set.range (sew e.system h i).left := by
  refine ⟨view e h A (toDual x),?_⟩
  symm
  apply RankIcc.ext
  have g := e.chamberPt_map_iso (-d) 0 (A * B) D ((e.chamberTensor (-d) 0).cyl B.obj x) i
  rw [e.chamberPt_cyl] at g
  exact congrArg (toDual (α := e.system D)) g

private lemma right (x : (e.chamber (-d) 0).pred B.obj) :
    view e h D (toDual ((e.chamber (-d) 0).map i.hom ((e.chamberTensor (-d) 0).lcyl A.obj x))) ∈
      Set.range (sew e.system h i).right := by
  refine ⟨view e h B (toDual x),?_⟩
  symm
  apply RankIcc.ext
  have g := e.chamberPt_map_iso (-d) 0 (A * B) D ((e.chamberTensor (-d) 0).lcyl A.obj x) i
  rw [e.chamberPt_lcyl] at g
  exact congrArg (toDual (α := e.system D)) g

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (s : Specialization v)
    {F : TFun C R.B} (f : S.Emb (R.wireOver F))

include h

public theorem chamber [EvalExtreme] [LMS.DichotomyAPI.{0}]
    (conv : LMS.ConvolutionAPI.{0}) :
    HasGlass (WinRead.chamber e s f d) d := by
  let row (W : C) (hw : 0 < S.mass W) : Row R.B :=
    ⟨F W, (), show 0 < R.rank (R.gen (F W)) by rwa [WinRead.rank_map_wire f]⟩
  intro W hw
  refine ⟨{ seg := room e.system h (row W hw)
            see := view e h (row W hw)
            mark := mark_view e h (row W hw)
            gaps := ?_
            splits := ?_ }⟩
  · intro x y
    have eq : (row W hw).dim = S.mass W := WinRead.rank_map_wire f W
    rw [← eq]
    exact gaps_view e h (row W hw) x y
  · intro X Y hx hy k
    let j : (row X hx * row Y hy).Iso (row W hw) :=
      ⟨(F.mul X Y).trans (F.iso k),rfl⟩
    refine ⟨_,_,_,stitch _ _ j ((conv _).mpr e.pure),?_,?_⟩
    · intro x
      change view e h (row W hw) (toDual ((e.chamber (-d) 0).map (F.map k.hom)
        (((e.chamberTensor (-d) 0).pull F).cyl Y x))) ∈ _
      rw [TensorPP.pull_cyl,← PP.map_seq]
      exact left e h _ _ _ j x
    · intro x
      change view e h (row W hw) (toDual ((e.chamber (-d) 0).map (F.map k.hom)
        (((e.chamberTensor (-d) 0).pull F).lcyl X x))) ∈ _
      rw [TensorPP.pull_lcyl,← PP.map_seq]
      exact right e h _ _ _ j x

end
end Glass

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
