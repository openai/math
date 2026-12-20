module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Initial

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} [Fintype ι]

/--
In raw units (no normalization of a record):
* `mass` and `score` are the mass of the grade, and length of its graded flag;
* `f i t s` is the graded-cut length at level s, at width 4−tk;
* `z i` is the trace diagonal correction determined by the signs of record i;
* `cost i s` is negative trace degree of that cut in the completion.

Summing the derivative estimates for the graded cut presentations over
the records gives a bound on total cost through the diagonal corrections.
Integrate this bound over levels of the flag. Thus total flag trace loss is
bounded by pairing the scores with these corrections.
-/
theorem trace_account {mass z score loss : ι → ℝ} {f : ι → ℝ → ℝ → ℝ}
    {cost : ι → ℝ → ℝ} {N : ℕ} {k : ℝ}
    (shortcut : ∀ s, ∃ u, ∀ᶠ t in 𝓝[≥] 0,
      ∑ i, f i t s = u * (4 - t * k) ^ N)
    (variation : ∀ i s, ∃ d,
      HasDerivWithinAt (fun t => f i t s) d (Ici 0) 0 ∧
      cost i s ≤ -(d + (N * k / 4 - z i) * f i 0 s))
    (center : ∑ i, z i * mass i = 0)
    (score_int : ∀ i, Integrable (fun s => f i 0 s - if s ≤ 0 then mass i else 0))
    (score_eq : ∀ i, score i = ∫ s, (f i 0 s - if s ≤ 0 then mass i else 0))
    (cost_int : ∀ i, Integrable (cost i))
    (loss_eq : ∀ i, loss i = ∫ s, cost i s) :
    ∑ i, loss i ≤ ∑ i, z i * score i := by
  simp_rw [loss_eq, score_eq, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => cost_int i),
      ← integral_finsetSum _ (fun i _ => (score_int i).const_mul (z i))]
  refine integral_mono
    (integrable_finsetSum _ (fun i _ => cost_int i))
    (integrable_finsetSum _ (fun i _ => (score_int i).const_mul (z i))) ?_
  intro s
  choose d hd hcost using fun i => variation i s
  obtain ⟨u, hu⟩ := shortcut s
  have at0 := hu.self_of_nhdsWithin self_mem_Ici
  have one : HasDerivWithinAt (fun t => ∑ i, f i t s) (∑ i, d i) (Ici 0) 0 :=
    HasDerivWithinAt.fun_sum fun i _ => hd i
  have lin : HasDerivAt (fun t => 4 - t * k) (-k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const k).const_sub 4
  have two : HasDerivWithinAt (fun t => ∑ i, f i t s)
      (-(N * k / 4 * ∑ i, f i 0 s)) (Ici 0) 0 := by
    refine HasDerivWithinAt.congr_of_eventuallyEq
      (HasDerivAt.hasDerivWithinAt ?_) hu at0
    rw [at0]
    convert (lin.fun_pow N).const_mul u using 1; try rfl
    cases N <;> simp [pow_succ]
    ring
  have eq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ one two
  refine (Finset.sum_le_sum fun i _ => hcost i).trans ?_
  simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, eq]
  by_cases hs : s ≤ 0
  · simp [hs, center]
  · simp [hs]

/--
Pick one good record. Here `width` is the pooled width divided by n,
`bits` the squared-distance cost of permuting, `loss` the trace loss
divided by √n (all raw, i.e. proportional to the grade's mass).
-/
theorem select {mass width bits loss : ι → ℝ} {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < ε)
    (mass_nn : ∀ i, 0 ≤ mass i)
    (bits_nn : ∀ i, 0 ≤ bits i)
    (loss_nn : ∀ i, 0 ≤ loss i)
    (width_le : ∀ i, width i ≤ a * mass i)
    (mass_sum : 0 < ∑ i, mass i)
    (width_sum : c * ∑ i, mass i ≤ ∑ i, width i)
    (bits_sum : ∑ i, bits i ≤ b * ∑ i, mass i)
    (loss_sum : ∑ i, loss i ≤ (c * ε / (8 * a)) * ∑ i, mass i) :
    ∃ i, 0 < mass i ∧
         c / 2 * mass i ≤ width i ∧
         bits i ≤ 8 * a * b / c * mass i ∧
         loss i ≤ ε * mass i := by
  have total : (∑ i, (c / 2 * mass i + c / (8 * b) * bits i + a / ε * loss i))
      < ∑ i, width i := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ c / 2 * (∑ i, mass i) + c / (8 * b) * (b * ∑ i, mass i)
          + a / ε * (c * ε / (8 * a) * ∑ i, mass i) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left bits_sum (by positivity)))
          (mul_le_mul_of_nonneg_left loss_sum (by positivity))
      _ = 3 / 4 * (c * ∑ i, mass i) := by field_simp; ring
      _ < _ := by cash only [hc, mass_sum, width_sum]
  obtain ⟨i, _, win⟩ := Finset.exists_lt_of_sum_lt total
  refine ⟨i, ?_⟩
  clear mass_sum width_sum bits_sum loss_sum total
  specialize mass_nn i
  specialize bits_nn i
  specialize loss_nn i
  specialize width_le i
  refine ⟨by cash, by cash, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < c / (8 * b) by positivity)
    calc
      _ ≤ a * mass i := by cash
      _ = _ := by field_simp
  · apply le_of_mul_le_mul_left _ (show 0 < a / ε by positivity)
    calc
      _ ≤ a * mass i := by cash
      _ = _ := by field_simp

end OAI.NumberTheory.BSD.C05.Initial
