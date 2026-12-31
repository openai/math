module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Seeing moment growth at a single evaluation

If one initial slope of X exceeds r, find a torsion Z (constrained to an
orbit under tensoring with X) such that tensoring by X multiplies its
degree by more than r. Used in P5 coefficient collisions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open MeasureTheory Filter
open scoped Ac Topology

variable {R : Arith} [SlopeTensor R] {v : Place R} (e : v.Eval)

omit [SlopeTensor R] in
private theorem lower {Y : R.C} (hy : IsTorsion Y) {s : Set v.Eval} (hs : MeasurableSet s) (t : ℝ)
    {r : ℝ} (h : ∀ a ∈ s, r ≤ a.trace Y t) :
    v.law.real s * r * v.weight ≤ R.deg Y := by
  let := hy
  apply le_trans _ (v.deg_reduce_le_deg (-t) 0 Y)
  apply (le_div_iff₀ v.weight_pos).mp
  change _ ≤ v.len (v.reduce (-t) 0 Y)
  rw [← v.integral_len (v.killed_reduce ..).isLocal]
  calc
    _ = ∫ a, s.indicator (fun _ => r) a ∂v.law := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ _ := integral_mono ((integrable_const r).indicator hs) (v.integrable_len _) fun a => by
      by_cases ha : a ∈ s
      · rw [Set.indicator_of_mem ha]
        exact h a ha
      · rw [Set.indicator_of_notMem ha]
        exact a.len_nonneg _

/-- Orbit-constrained moment growth from a single evaluation. -/
public theorem moment {X : R.C} {r : ℝ} (hr : 0 ≤ r) (hr' : r < e.slope X 0)
    {A : Type*} (Z : A → R.C) (a : A)
    (hl : ∀ i, IsTorsion (Z i)) (hp : 0 < e.slope (Z a) 0)
    (step : ∀ i, ∃ j, Nonempty (IsoA (Z j) (X ⊗ₒ Z i))) :
    ∃ i, 0 < R.deg (Z i) ∧ r * R.deg (Z i) < R.deg (X ⊗ₒ Z i) := by
  obtain ⟨q,hrq,hq⟩ := exists_between hr'
  have pq := hr.trans_lt hrq
  -- Find an open set witnessing the lower bounds.
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hX,hZ⟩ := (pos.and (((e.slope_right X 0).tendsto.eventually
    (lt_mem_nhds hq)).and ((e.tendsto_trace_div (Z a)).eventually (lt_mem_nhds hp)))).exists
  change 0 < t at ht
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_pos_iff_of_pos_right ht).mp hZ)
  let s := {u : v.Eval | q < u.slope X t} ∩ {u : v.Eval | c < u.trace (Z a) t}
  have hs : IsOpen s := ((lowerSemicontinuous_slope v X t).isOpen_preimage q).inter
    (isOpen_lt continuous_const (continuous_trace v _ t))

  have ps : 0 < v.law.real s :=
    ENNReal.toReal_pos (hs.measure_pos v.law ⟨e,hX,hc'⟩).ne' (measure_ne_top _ _)
  by_contra! bad
  have pw := v.weight_pos
  have growth (n : ℕ) : ∃ i, R.deg (Z i) ≤ r^n * R.deg (Z a) ∧
      ∀ u ∈ s, q^n * c ≤ u.trace (Z i) t := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_mul]
      exact ⟨a,le_rfl,fun _ hu => hu.2.le⟩
    | succ n ih =>
      obtain ⟨i,hdeg,htr⟩ := ih
      obtain ⟨j,⟨iso⟩⟩ := step i
      refine ⟨j, ?_, ?_⟩
      · rw [R.deg_iso iso, pow_succ', mul_assoc]
        exact (bad i (lt_of_lt_of_le (by positivity)
          (lower (hl i) hs.measurableSet t htr))).trans (mul_le_mul_of_nonneg_left hdeg hr)
      · intro u hu
        rw [u.trace_iso iso, pow_succ', mul_assoc]
        exact (mul_le_mul hu.1.le (htr u hu) (by positivity) (u.slope_nonneg X t)).trans
          (u.slope_mul_trace_le ..)

  -- Incompatible growth rates.
  have low (n : ℕ) :
      v.law.real s * c * v.weight ≤ (r/q)^n * R.deg (Z a) := by
    obtain ⟨i,hdeg,htr⟩ := growth n
    rw [div_pow, div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos pq n)).mpr
    refine le_trans ?_ ((lower (hl i) hs.measurableSet t htr).trans hdeg)
    exact le_of_eq (by ring)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr pq.le) ((div_lt_one pq).mpr hrq)).mul_const (R.deg (Z a))
  rw [zero_mul] at lim
  exact (ge_of_tendsto' lim low).not_gt (by positivity)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
