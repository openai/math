module

public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boost

/-!
# Posting and projection of bills on Arith bundles
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [Coherent R] [Complete R]
    {v : R.Place} (s : Specialization v) [s.Good] (Y : R.Bundle)

private def vista : Vista Y.Cut (v.weight * ·) where
  W t := Sb (v.reduce 0 t Y.obj)
  sp t := s.sp 0 t Y
  inc t H := (v.slide 0 t 0 H Y.obj).push
  back t H := (v.slide 0 t 0 H Y.obj).pull
  gc _ _ := Mor.gc _
  sp_mono _ := s.sp_mono ..
  rk_sp ht u := by rw [s.rk_sp, width, sub_zero, max_eq_left ht]
  mass ht := by rw [← s.sp_top, s.rk_sp, width, sub_zero, max_eq_left ht]
  inc_inc _ h h' z := by
    rw [← Mor.seq_push, v.slide_seq_slide le_rfl h le_rfl h']
  rk_inc_inf ht h z u := by
    rw [← Mor.push_inf_pull, s.slide_prefix_pull_sp ht h]
    exact R.deg_push_of_monic (v.slide_prefix_monic ht h _) _

public theorem bill_eq {H : ℝ} {x : Score Y.Cut}
    (hH : 0 ≤ H) (hx : x ≤ Score.constant H) (u) :
    s.bill Y x u = rk (s.post Y H x ⊓ s.sp 0 H Y u) / v.weight :=
  congrArg (· / _) ((vista s Y).bill_eq hH hx u)

private def proj {X Y : R.C} [IsTorsion X] [IsTorsion Y] {f : Mor X Y} (h : f.Epic) :
    RankProjection (Sb X) (Sb Y) where
  map := f.push
  comap := f.pull
  gc := f.gc
  mc := h.push_pull
  cm x := by rw [f.pull_push, f.pull_bot]
  rc y := by
    rw [f.pull_bot, add_comm]
    exact R.deg_pull_of_epic h y

public theorem project_bill {X Y : R.Bundle} {f : Mor X.obj Y.obj}
    (hf : f.Epic) (hg : (X.map Y f).Epic) :
    (RankProjection.ofEpic hg).Bills (s.bill X) (s.bill Y) := by
  let p : (vista s X).Projection (vista s Y) (RankProjection.ofEpic hg) := {
    win t := proj ((v.reduce_rightExact 0 t).map_epic hf)
    win_inc {t H} _ _ z := show
        ((v.reduce 0 H).map f).push ((v.slide 0 t 0 H _).push z) =
        (v.slide 0 t 0 H _).push (((v.reduce 0 t).map f).push z) from by
      erw [← Mor.seq_push, ← v.slide_nat, Mor.seq_push]
    win_sp_le _ := s.push_sp_le _ _ X Y f }
  intro x y hx hy hx0 hy0 u
  simp only [bill, ← sub_div]
  exact (p.bills x y hx hy hx0 hy0 u).div_const _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
