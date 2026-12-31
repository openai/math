module

public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epic
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boost

/-!
# Posting and projection of bills in AR
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AR
open ArithmeticIntersections

variable {I : Type} {n : I → ℝ} (R : AR n) (v : I) (X : R.C)

private def vista : Vista (Sb (R.gen X)) id where
  W t := Sb (R.win v X 0 t)
  sp t u := R.sp v u 0 t
  inc t H := ((R.win v X).ch 0 t 0 H).push
  back t H := ((R.win v X).ch 0 t 0 H).pull
  gc _ _ := Mor.gc _
  sp_mono _ := fun _ _ h => R.sp_mono v h _ _
  rk_sp ht u := by rw [R.rk_sp, sub_zero, max_eq_left ht]; rfl
  mass ht := by rw [Sb.rk_top, Sb.rk_top, R.len_win, sub_zero, max_eq_left ht]; rfl
  inc_inc _ h h' z := by
    rw [← Mor.seq_push, (R.win v X).ch_trans le_rfl h le_rfl h']
  rk_inc_inf ht h z u := by
    rw [← Mor.push_inf_pull, (R.sp_strict v u).pull ht h]
    exact (len _).sb_push_monic ((R.win_law v X).cut ht h).monic _

public theorem bill_eq {H : ℝ} {x : Score (Sb (R.gen X))}
    (hH : 0 ≤ H) (hx : x ≤ Score.constant H) (u) :
    R.bill v X x u = rk (R.post v X H x ⊓ R.sp v u 0 H) :=
  (vista R v X).bill_eq hH hx u

public theorem project_bill {X Y : R.C} {f : Mor X Y}
    (hf : (R.gen.map f).Epic)
    (hw : ∀ H, (((R.win v).map f).seg 0 H).Epic) :
    (RankProjection.ofEpic hf).Bills (R.bill v X) (R.bill v Y) := by
  apply Vista.Projection.bills (R := vista R v X) (S := vista R v Y)
  exact {
    win t := RankProjection.ofEpic (hw t)
    win_inc {t H} _ h z := show
        (((R.win v).map f).seg 0 H).push (((R.win v X).ch 0 t 0 H).push z) =
        ((R.win v Y).ch 0 t 0 H).push ((((R.win v).map f).seg 0 t).push z) from by
      erw [← Mor.seq_push, Mor.seg_nat _ le_rfl h, Mor.seq_push]
    win_sp_le _ := fun h => R.sp_natural v f h _ _ }

end OAI.NumberTheory.Langlands.AR
