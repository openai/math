module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Lag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ReadCut

/-! # Place identification from the lag criterion -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} [SlopeTensor S] [TotalOnKit S]
  {i : TMap R S} (hr : ∀ A, S.rank (i.g A) = R.rank A)
  {v w : S.Place}

include hr

private theorem close {s t : ℝ} {g : Gauge R} (h : g.Tight i w s t) :
    (w.proj 0 t (i.c g.U.quot)).IsIso := by
  have := image_torsion hr g
  apply iso_torsion_of_epic (w.proj_epic _ _ _)
  rw [w.deg_shift, IsTorsion.rk_eq, zero_mul, add_zero, deg_reduce_trace, sub_zero,
    ← h.spends, ← w.totalOn_univ, Place.totalOn, setIntegral_univ]
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  exact .of_forall fun e => by
    dsimp
    rw [(h.between e).upper.loss, ENNReal.toReal_ofReal (e.trace_nonneg ..)]

public theorem place_eq
    (hv : v.weight = 1) (hw : w.weight = 1)
    (approx : ∀ d ε, 0 < d → 0 < ε → ∃ k : Gauge R, k.Approx i v d ε)
    (tight : ∀ s t, 0 < s → s < t → ∃ g : Gauge R, g.Tight i w s t)
    (agree : ∀ (k : Gauge R) (e : v.Eval), 0 < e.slope (i.c k.U.quot) 0 →
      ∀ f : w.Eval, ∀ X, e.slope (i.c X) 0 = f.slope (i.c X) 0) :
    v = w := by
  apply Place.eq_of_late (hv.trans hw.symm)
  intro u t hu ht
  apply Place.path_le_of_degree hu (hu.trans ht.le)
  obtain ⟨s, hus, hst⟩ := exists_between ht
  obtain ⟨g, hg⟩ := tight s t (hu.trans_lt hus) hst
  rw [deg_reduce_trace, sub_zero]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  apply le_trans (b := ∫ _ : v.Eval, u ∂v.law)
  · simp
  refine integral_mono (integrable_const _) ((Place.Eval.continuous_trace ..)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro e
  have h := read hr hv hw approx agree hu hus g hg.between e
  apply le_of_mul_le_mul_left _ g.pos
  refine h.trans ?_
  let X := i.c g.U.quot
  calc
    _ = e.trace (w.shift t X) u := by
      rw [w.shift_obj, e.trace_iso (tBraid ..)]
      exact ((e.trace_tensor_bundle (w.lineBundle t) X u).trans
        (by simp [Bundle.rank, X, Place.lineBundle])).symm
    _ = e.trace (w.reduce 0 t X) u := e.trace_iso (close hr hg).iso _
    _ ≤ e.trace (w.reduce 0 t (i.c g.B.obj)) u :=
      e.trace_le_of_epic ((w.reduce_rightExact 0 t).map_epic
        (i.exactC.map_epic g.U.proj_epic)) _
    _ = _ := (e.trace_tensor_bundle (i.bundle g.B) _ _).trans
      (congrArg (· * _) (hr _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
