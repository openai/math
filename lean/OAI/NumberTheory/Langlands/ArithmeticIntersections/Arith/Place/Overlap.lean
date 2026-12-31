module

import OAI.MeasureTheory.Langlands.NonnegAdditive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Double-lock symmetry

Depth of one lock, truncated, seen from another. The symmetry identity
weights initial slopes by this depth; proved by shrinking both locks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter
open scoped Ac ENNReal Topology

variable {R : Arith}

variable [SlopeTensor R]
variable (v w : R.Place) {s : ℝ}

/-- Depth overlap [0,1], on v observing w. -/
def lap (e : v.Eval) : ℝ := e.trace (w.lock 1).quot 1

lemma loss_lock_mul (e : v.Eval) (hs : 0 ≤ s) :
    e.loss (w.lock s).quot = ENNReal.ofReal s * e.loss (w.lock 1).quot :=
  scale_nonnegAdditive (fun t => e.loss (w.lock t).quot)
    (by simp only [lock_zero, Ideal.loss_one])
    (fun a b ha hb => by rw [lock_add w ha hb, Ideal.loss_mul]) hs

lemma ofReal_lap (e : v.Eval) :
    ENNReal.ofReal (v.lap w e) = min 1 (e.loss (w.lock 1).quot) := by
  rw [lap, Ideal.trace_quot, ENNReal.ofReal_one]

omit [SlopeTensor R] in
lemma lap_nonneg (e : v.Eval) : 0 ≤ v.lap w e := e.trace_nonneg ..

lemma lap_le_one (e : v.Eval) : v.lap w e ≤ 1 := by
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_lap, ENNReal.ofReal_one]
  exact min_le_left ..

omit [SlopeTensor R] in
lemma continuous_lap : Continuous (v.lap w) := Eval.continuous_trace ..

lemma trace_lap (e : v.Eval) (hs : 0 ≤ s) : e.trace (w.lock s).quot s = s * v.lap w e := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (e.trace_nonneg ..)
    (mul_nonneg hs (lap_nonneg ..)), Ideal.trace_quot, loss_lock_mul _ _ e hs,
    ENNReal.ofReal_mul hs, ofReal_lap, mul_min_of_nonneg _ _ zero_le, mul_one]

lemma lap_one_of_le (h : w.lock 1 ≤ v.lock 1) (e : v.Eval) : v.lap w e = 1 := by
  have q := Ideal.loss_anti e h
  dsimp only at q
  rw [v.loss_lock e zero_le_one, ENNReal.ofReal_one] at q
  rw [← ENNReal.ofReal_eq_ofReal_iff (lap_nonneg ..) zero_le_one, ofReal_lap,
    ENNReal.ofReal_one, min_eq_left q]

lemma loss_lock_of_one {e : v.Eval} (h : v.lap w e = 1) (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ e.loss (w.lock s).quot := by
  have q := (v.ofReal_lap w e).trans_le (min_le_right ..)
  rw [h, ENNReal.ofReal_one] at q
  rw [loss_lock_mul _ _ e hs]
  exact le_mul_of_one_le_right zero_le q

lemma loss_lock_of_zero {e : v.Eval} (h : v.lap w e = 0) (hs : 0 ≤ s) :
    e.loss (w.lock s).quot = 0 := by
  have q := (v.ofReal_lap w e).ge
  rw [h, ENNReal.ofReal_zero, min_le_iff, or_iff_right (not_le.mpr zero_lt_one),
    nonpos_iff_eq_zero] at q
  rw [loss_lock_mul _ _ e hs, q, mul_zero]

private lemma shrinking (X : R.C) (Y : ℝ → R.C) (f : v.Eval → ℝ)
    (bf : ∀ e, f e ≤ 1)
    (h : ∀ (e : v.Eval) {s}, 0 ≤ s →
      s * (f e * e.slope X s) ≤ e.trace (Y s) s ∧ e.trace (Y s) s ≤ s * (f e * e.slope X 0)) :
    Tendsto (fun s => R.deg (Y s ⊗ₒ (v.lock s).quot) / s) (𝓝[>] 0)
      (𝓝 (∫ e, f e * e.slope X 0 ∂v.rawLaw)) := by
  have p : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨A,q,hA,hq⟩ := R.cover' X
  let B : R.Bundle := @Bundle.of R A ⟨hA⟩
  suffices l : Tendsto (fun s => ∫ e, e.trace (Y s) s / s ∂v.rawLaw) (𝓝[>] 0)
      (𝓝 (∫ e, f e * e.slope X 0 ∂v.rawLaw)) from
    l.congr' (p.mono fun s hs => by dsimp only; rw [integral_div, v.integral_lock _ hs.le])
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B.rank)
  · exact .of_forall fun s =>
      ((Eval.continuous_trace v (Y s) s).div_const s).aestronglyMeasurable
  · refine p.mono fun s hs => .of_forall fun e => ?_
    rw [Real.norm_of_nonneg (div_nonneg (e.trace_nonneg ..) hs.le), div_le_iff₀' hs]
    exact (h e hs.le).2.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (e.slope_nonneg ..) (bf e)).trans
        ((e.slope_le_of_epic hq _).trans_eq (e.slope_bundle B _))) hs.le)
  · exact integrable_const _
  · refine .of_forall fun e =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((e.slope_right X 0).tendsto.const_mul (f e)) tendsto_const_nhds
        (p.mono fun s hs => (le_div_iff₀' hs).mpr (h e hs.le).1)
        (p.mono fun s hs => (div_le_iff₀' hs).mpr (h e hs.le).2)

lemma shrink (X : R.C) :
    Tendsto (fun s => R.deg (X ⊗ₒ (v.lock s).quot) / s) (𝓝[>] 0)
      (𝓝 (∫ e, e.slope X 0 ∂v.rawLaw)) := by
  simpa only [one_mul] using v.shrinking X (fun _ => X) (fun _ => 1)
    (fun _ => le_rfl) (by intro e s hs; simpa [mul_comm] using e.trace_bounds X hs)

private lemma lap_shrink (X : R.C) :
    Tendsto (fun s => R.deg ((X ⊗ₒ (w.lock s).quot) ⊗ₒ (v.lock s).quot) / s) (𝓝[>] 0)
      (𝓝 (∫ e, v.lap w e * e.slope X 0 ∂v.rawLaw)) := by
  apply v.shrinking X _ _ (v.lap_le_one w)
  intro e s hs
  rw [← mul_assoc, ← mul_assoc s, ← v.trace_lap w e hs]
  exact ⟨(mul_comm ..).trans_le (e.slope_mul_trace_le ..),
    (e.trace_le_slope_mul ..).trans_eq (mul_comm ..)⟩

lemma lap_integral (X : R.C) :
    (∫ e, v.lap w e * e.slope X 0 ∂v.rawLaw)
      = ∫ e, w.lap v e * e.slope X 0 ∂w.rawLaw := by
  refine tendsto_nhds_unique ((v.lap_shrink w X).congr ?_) (w.lap_shrink v X)
  intro s
  congr 1
  exact R.deg_iso ((tAssoc ..).trans (((tLeft X).iso (tBraid ..)).trans (tAssoc ..).symm))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
