module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Calibration

/-!
Coherent backdrop and lag test. This extends one half of the probe bound
to a more general coherent backdrop and one-sided depth, for comparing
coherent tensor categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Area

open ArithmeticIntersections Arith Filter MeasureTheory
open scoped Ac Topology

/-- Exact coherent backdrop preserving products at slope and bundles
at slope. -/
structure Backdrop (R S : Arith) [SlopeTensor S] where
  c : AF R.C S.C
  exactC : c.Exact
  tensor {v : S.Place} (e : v.Eval) (X Y) (x) :
    e.slope (c (X ⊗ₒ Y)) x = e.slope (c X) x * e.slope (c Y) x
  rank {v : S.Place} (e : v.Eval) (B : R.Bundle) (x) :
    e.slope (c B.obj) x = B.rank

namespace Backdrop

variable {R S S' : Arith} [SlopeTensor S] [SlopeTensor S']
    (i : Backdrop R S) (i' : Backdrop R S')
    {v : S.Place} {v' : S'.Place} {e : v.Eval} {e' : v'.Eval} {g : Gauge R}

def ofTMap (i : TMap R S) (hi : ∀ A, S.rank (i.g A) = R.rank A) :
    Backdrop R S where
  c := i.c
  exactC := i.exactC
  tensor := Gauge.eval_slope_tensor i
  rank := Gauge.eval_slope_bundle hi

def Covers (g : Gauge R) (e : v.Eval) (s : ℝ) : Prop :=
  g.B.rank * s ≤ e.trace (i.c g.U.quot) s

theorem gauge_slope_le (g : Gauge R) (e : v.Eval) (x : ℝ) :
    e.slope (i.c g.U.quot) x ≤ g.B.rank :=
  (e.slope_le_of_epic ((i.exactC g.U.short).epic) _).trans_eq
    (rank i e g.B x)

theorem deficit_probe (g : Gauge R) (X : R.C) {u : ℝ} (hu : 0 ≤ u) :
    e.slope (i.c X) u * (g.B.rank * u - e.trace (i.c g.U.quot) u) ≤
      e.slope (i.c (g.probe X)) 0 * u := by
  refine le_trans ?_ (e.trace_bounds _ hu).2
  refine le_trans ?_ (sub_le_iff_le_add.mpr (e.trace_short (i.exactC (Gauge.short g X)) u))
  have er (Y : R.C) : e.trace (i.c Y) u = ∫ r in (0:ℝ)..u, e.slope (i.c Y) r := by
    rw [intervalIntegral.integral_of_le hu, e.integral_slope]
  have ez : g.B.rank * u = ∫ _ in (0:ℝ)..u, g.B.rank := by simp [mul_comm]
  have ht (Y : R.C) : IntervalIntegrable (e.slope (i.c Y)) volume 0 u :=
    (e.slope_anti _).intervalIntegrable
  rw [er, er, er, ez, ← intervalIntegral.integral_sub intervalIntegrable_const (ht _),
      ← intervalIntegral.integral_sub (ht _) (ht _),
      ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hu
    ((intervalIntegrable_const.sub (ht _)).const_mul _) ((ht _).sub (ht _)) ?_
  intro r hr
  rw [tensor, tensor, rank i, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (e.slope_anti _ hr.2)
    (sub_nonneg.mpr (gauge_slope_le i g _ _))

theorem slope_quot {s} (hg : i.Covers g e s) {u} (hu : 0 ≤ u) (hus : u < s) :
    e.slope (i.c g.U.quot) u = g.B.rank := by
  apply e.slope_eq_of_trace _ _ hu hus
  · exact i.gauge_slope_le g _ _
  · exact le_antisymm ((e.trace_bounds _ (hu.trans hus.le)).2.trans (mul_le_mul_of_nonneg_right
      (i.gauge_slope_le g _ _) (hu.trans hus.le))) hg

theorem probe_le {s} (hg : i.Covers g e s) (X) (hs : 0 ≤ s) :
    e.slope (i.c (g.probe X)) 0 ≤ e.slope (i.c X) s * g.B.rank := by
  let Y := X ⊗ₒ g.B.obj
  have he : e.trace (i.c (X ⊗ₒ g.U.quot)) s = e.trace (i.c Y) s := by
    simp_rw [← e.integral_slope, ← intervalIntegral.integral_of_le hs]
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hs]
    intro u hu
    rw [tensor, slope_quot i hg hu.1.le hu.2, show Y = X ⊗ₒ g.B.obj from rfl, tensor, rank]
  refine le_of_tendsto (e.tendsto_trace_div _) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  rw [div_le_iff₀ hd]
  have h := e.trace_short_add (i.exactC (Gauge.short g X)) hd.le hs
  rw [he] at h
  refine (le_sub_iff_add_le.mpr h).trans ?_
  simpa only [Y, tensor, rank, add_sub_cancel_right] using
    (e.trace_sub_bounds (i.c Y) hs (le_add_of_nonneg_left hd.le)).2

variable (h : ∀ X, e'.slope (i'.c X) 0 = e.slope (i.c X) 0)

include h

/-- If model 2 is still reading igher at some time, a model 1 gauge must
remain entirely full through that time. -/
theorem trace_full_of_lag {X : R.C} {s u : ℝ}
    (hg : i.Covers g e s) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hx : e.slope (i.c X) s < e'.slope (i'.c X) u) :
    g.B.rank * u ≤ e'.trace (i'.c g.U.quot) u := by
  by_contra! hu'
  refine hx.not_ge (Gauge.amplify_pair (fun Y => e'.slope (i'.c Y) u)
    (fun Y => e.slope (i.c Y) s) (· ⊗ₒ ·)
    (fun _ _ => tensor ..) (fun _ _ => tensor ..)
    (s := g.B.rank * u) (sub_pos.mpr hu') ?_ X (e.slope_nonneg ..))
  intro Y
  refine (deficit_probe i' g Y hu).trans ?_
  rw [h, ← mul_assoc _ _ u]
  exact mul_le_mul_of_nonneg_right (i.probe_le hg Y hs) hu

theorem cross_full {k : Gauge R} {s a u : ℝ}
    (hg : i.Covers g e s) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hk : i'.Covers k e' a) (hua : u < a) :
    g.B.rank * u ≤ e'.trace (i'.c g.U.quot) u ∨
      k.B.rank * s ≤ e.trace (i.c k.U.quot) s := by
  by_cases hx : e.slope (i.c k.U.quot) s < e'.slope (i'.c k.U.quot) u
  · exact .inl (trace_full_of_lag i i' h hg hs hu hx)
  · right
    rw [← i'.slope_quot hk hu hua]
    exact (mul_le_mul_of_nonneg_right (not_lt.mp hx) hs).trans (e.trace_bounds _ hs).1

end Backdrop
end OAI.NumberTheory.Langlands.FundamentalCurve.Area
