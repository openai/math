module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TensorDerivative
import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Backdrop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-! # If tangents agree and both places are readable, their clocks match

An exact gauge full at s at all evaluations of the first place is also
full at any u<s at all evaluations of the second. Use approximate gauges
of intermediate duration d, and the lag test.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} [SlopeTensor S] {i : TMap R S} {v w : S.Place} {s t u : ℝ}

private theorem shortage_bound (hr : ∀ A, S.rank (i.g A) = R.rank A)
    (hw : w.weight = 1) (hu : 0 ≤ u) (hs : 0 < s) (g k : Gauge R)
    (hg : ∀ e : w.Eval, g.Between i e s t)
    (e : v.Eval)
    (agree : 0 < e.slope (i.c k.U.quot) 0 →
      ∀ f : w.Eval, ∀ X, e.slope (i.c X) 0 = f.slope (i.c X) 0)
    (short : e.trace (i.c g.U.quot) u < g.B.rank * u) :
    e.slope (i.c k.U.quot) u * s ≤ S.deg (i.c k.U.quot) := by
  have := image_torsion hr k
  refine le_trans ?_ (w.deg_reduce_le_deg 0 s _)
  rw [deg_reduce_trace, hw, one_mul, sub_zero]
  apply le_trans (b := ∫ _ : w.Eval, e.slope (i.c k.U.quot) u * s ∂w.law)
  · simp
  refine integral_mono (integrable_const _) ((Place.Eval.continuous_trace ..)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro f
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hs.le) (f.trace_bounds _ hs.le).1
  by_contra! h
  have := agree (((f.slope_nonneg ..).trans_lt h).trans_le (e.slope_anti _ hu)) f
  exact short.not_ge (Area.Backdrop.trace_full_of_lag (.ofTMap i hr) (.ofTMap i hr)
    this (by
      change _ ≤ f.trace (i.c g.U.quot) s
      rw [(hg f).lower, max_eq_left hs.le]) hs.le hu h)

public theorem read (hr : ∀ A, S.rank (i.g A) = R.rank A)
    (hv : v.weight = 1) (hw : w.weight = 1)
    (approx : ∀ d ε, 0 < d → 0 < ε → ∃ k : Gauge R, k.Approx i v d ε)
    (agree : ∀ (k : Gauge R) (e : v.Eval), 0 < e.slope (i.c k.U.quot) 0 →
      ∀ f : w.Eval, ∀ X, e.slope (i.c X) 0 = f.slope (i.c X) 0)
    (hu : 0 ≤ u) (hus : u < s) (g : Gauge R)
    (hg : ∀ e : w.Eval, g.Between i e s t)
    (x : v.Eval) :
    g.B.rank * u ≤ x.trace (i.c g.U.quot) u := by
  classical
  by_contra! hx
  let E := {e : v.Eval | e.trace (i.c g.U.quot) u < g.B.rank * u}
  have hopen : IsOpen E := isOpen_lt (Place.Eval.continuous_trace ..) continuous_const
  have hE : 0 < v.law.real E :=
    ENNReal.toReal_pos (hopen.measure_pos v.law ⟨x, hx⟩).ne' (measure_ne_top _ _)
  obtain ⟨d, hud, hds⟩ := exists_between hus
  obtain ⟨c, hdc, hcs⟩ := exists_between hds
  have hd := hu.trans_lt hud
  have hs := hd.trans hds
  let lag := (1 - c/s) * (d-u)
  have hlag : 0 < lag :=
    mul_pos (sub_pos.mpr ((div_lt_one hs).mpr hcs)) (sub_pos.mpr hud)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (sub_pos.mpr hdc) (mul_pos hE hlag))
  obtain ⟨hε₁, hε₂⟩ := lt_min_iff.mp hε'
  obtain ⟨k, hk⟩ := approx d ε hd hε
  obtain ⟨hl, hr'⟩ := hk.bounds hr hd.le
  rw [hv, one_mul] at hl hr'
  rw [deg_reduce_trace, hv, one_mul, sub_zero] at hl
  refine (not_lt_of_ge hl) ?_
  have hc := (integrable_const (lag * k.B.rank) (μ := v.law)).indicator hopen.measurableSet
  have bound (e : v.Eval) (r) (h : 0 ≤ r) :
      e.trace (i.c k.U.quot) r ≤ k.B.rank * r :=
    (e.trace_bounds _ h).2.trans (mul_le_mul_of_nonneg_right ((Area.Backdrop.ofTMap i hr).gauge_slope_le k _ _) h)
  calc
    _ ≤ ∫ e, k.B.rank * d - E.indicator (fun _ => lag * k.B.rank) e ∂v.law := by
      refine integral_mono ((Place.Eval.continuous_trace ..)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((integrable_const _).sub hc) ?_
      intro e
      dsimp only
      by_cases he : e ∈ E
      · rw [Set.indicator_of_mem he]
        have h := shortage_bound hr hw hu hs g k hg e (agree _ _) he
        have h' : e.slope (i.c k.U.quot) u ≤ (c/s) * k.B.rank := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hs]
          exact (h.trans hr').trans
            (mul_le_mul_of_nonneg_right (by linarith) k.pos.le)
        have h'' := (e.trace_sub_bounds _ hu hud.le).2.trans
          (mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hud.le))
        dsimp only [lag]
        linarith [bound e u hu]
      · rw [Set.indicator_of_notMem he, sub_zero]
        exact bound _ _ hd.le
    _ < _ := by
      rw [integral_sub (integrable_const _) hc, integral_indicator hopen.measurableSet,
        setIntegral_const, integral_const, probReal_univ, one_smul, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_right hε₂ k.pos]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
