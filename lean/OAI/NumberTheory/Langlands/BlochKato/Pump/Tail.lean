module

public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# A clip error estimate for repetitions

If normalized scores are formed by repeated doubling (tensor-independent
centered copies), the distance to a fixed clip is eventually small. No
fourth moment hypothesis needed. Rather than use CLT, we propagate a tail
inequality in the original laws.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open MeasureTheory Set Filter

private def tail (k x : ℝ) := x - max (min x k) (-k)

variable {k : ℝ}

private theorem tail_le {x c : ℝ} (h : |c| ≤ k) : |tail k x| ≤ |x - c| := by
  rw [abs_le] at h
  unfold tail
  rw [abs_le]
  have := le_abs_self (x - c)
  have := neg_le_abs (x - c)
  have := abs_nonneg (x - c)
  rcases le_total x k with hx|hx
  · rw [min_eq_left hx]
    rcases le_total x (-k) with hy|hy
    · rw [max_eq_right hy]; constructor <;> linarith
    · rw [max_eq_left hy]; constructor <;> linarith
  · rw [min_eq_right hx, max_eq_left (by linarith : -k ≤ k)]
    constructor <;> linarith

private theorem tail_zero {x : ℝ} (h : |x| ≤ k) : tail k x = 0 := by
  simpa using tail_le (x:=x) h

private theorem tail_add (hk : 0 < k) (x y : ℝ) :
    tail k (x+y)^2 ≤ tail k x ^ 2 + tail k y ^ 2 +
      2 * (tail k x * y + x * tail k y) + (6/k^2) * (x^2 * y^2) := by
  wlog h : |y| ≤ |x|
  · simpa only [add_comm, mul_comm] using this hk y x (le_of_not_ge h)
  by_cases s : 2*|x| ≤ k
  · rw [tail_zero (by linarith [abs_add_le x y] : |x+y| ≤ k),
        tail_zero (by linarith : |x| ≤ k),tail_zero (by linarith : |y| ≤ k)]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero,
      add_zero,zero_add]
    positivity
  have c : |x - tail k x| ≤ k := by
    unfold tail
    rw [sub_sub_cancel, abs_le]
    exact ⟨le_max_right .., max_le (min_le_right ..) (by linarith)⟩
  refine (sq_le_sq.mpr (tail_le (x:=x+y) c)).trans ?_
  have a : k^2 ≤ 2^2 * x^2 := by
    simpa [mul_pow] using (pow_le_pow_left₀ hk.le (not_le.mp s).le 2)
  field_simp
  by_cases b : |y| ≤ k
  · rw [tail_zero b]
    linear_combination y^2 * a + 2 * sq_nonneg (x*y)
  have w := sq_le_sq.mpr (by rw [abs_of_pos hk]; exact (not_le.mp b).le : |k| ≤ |y|)
  linear_combination y^2 * a + x^2 * w + sq_nonneg (x*y) + k^2 * sq_nonneg (x + tail k y)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Clip error after subtracting a variance allowance. -/
def debit (X : Score2 L) (k : ℝ) :=
  dist (X.clip (-k) k) X ^ 2 - 3 / k^2 * (dist X 0 ^ 2)^2

private theorem clip_error (X : Score2 L) (k : ℝ) :
    dist (X.clip (-k) k) X ^ 2 = ∫ t, tail k t ^ 2 ∂X.law := by
  change (X.toScore.clip _ _).d2 X ^ 2 = _
  rw [Score.d2_clip_eq,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_congr_ae (.of_forall fun _ => by dsimp [tail]; ring)

/-- Debit grows by at most a factor of two upon doubling.
The norm hypothesis is redundant but convenient. -/
theorem debit_double (X Y : Score2 L) (center : X.mean = 0) (rank : rk (⊤:L) = 1)
    (dbl : Y.law = (X.law.prod X.law).map (fun p => p.1 + p.2))
    (norm : dist Y 0 ^ 2 = 2 * dist X 0 ^ 2)
    (hk : 0 < k) :
    debit Y k ≤ 2 * debit X k := by
  have b (x : ℝ) : |tail k x| ≤ |x| := by
    simpa using tail_le (x:=x) (c:=0) (by simpa using hk.le)
  have mt : Measurable (tail k) := by unfold tail; fun_prop
  have mf := mt.pow_const 2
  have a : Integrable (fun x => x) X.law := X.l2.l1
  have c : Integrable (fun x => x^2) X.law := X.l2
  have h := a.mono mt.aestronglyMeasurable (.of_forall fun x => b x)
  have j := c.mono mf.aestronglyMeasurable
    (.of_forall fun x => by
      simpa only [norm_pow,Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b x) 2)
  have m : ∫ x, (1:ℝ) ∂X.law = 1 := by simp [Score.law_real_univ,rank]
  have e : ∫ x, x ∂X.law = 0 := center
  have v : ∫ x, x^2 ∂X.law = dist X 0 ^ 2 := by
    rw [← Score.pair_self_eq_integral,Score2.dist_eq,
        Score.d2_sq X.l2 (Score2.l2 _)]
    simp

  have g : (∫ t, tail k t ^ 2 ∂Y.law) ≤
      2 * (∫ t, tail k t ^ 2 ∂X.law) + (6/k^2) * (dist X 0 ^ 2)^2 := by
    rw [dbl,integral_map (by fun_prop) mf.aestronglyMeasurable]
    have i1 : Integrable (fun _ => (1:ℝ)) X.law := integrable_const _
    have w := j.mul_prod i1
    have z := i1.mul_prod j
    have r := ((h.mul_prod a).add (a.mul_prod h)).const_mul 2
    have d := (c.mul_prod c).const_mul (6/k^2)
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (((w.add z).add r).add d) ?_) ?_
    · exact .of_forall fun p => by simpa using tail_add hk p.1 p.2
    rw [integral_add' ((w.add z).add r) d, integral_add' (w.add z) r, integral_add' w z,
      integral_const_mul (2:ℝ), integral_const_mul (6/k^2),
      integral_add' (h.mul_prod a) (a.mul_prod h),
      integral_prod_mul (fun x => tail k x ^ 2) (fun _ => 1),
      integral_prod_mul (fun _ => 1) (fun x => tail k x ^ 2),
      integral_prod_mul (tail k) (fun x => x),
      integral_prod_mul (fun x => x) (tail k),
      integral_prod_mul (fun x => x^2) (fun x => x^2), m,e,v]
    exact le_of_eq (by ring)
  rw [debit,debit,norm,clip_error,clip_error]
  linear_combination g

theorem clip_scaled (X : Score2 L) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dist ((X.scale t).clip (-(t*k)) (t*k)) (X.scale t) ^ 2 =
      t^2 * dist (X.clip (-k) k) X ^ 2 := by
  rw [clip_error,clip_error]
  have hm : Measurable (tail (t*k)) := by unfold tail; fun_prop
  rw [Score2.toScore_scale,(X.realizes.scale ht).law,
      integral_map (by fun_prop) (hm.pow_const 2).aestronglyMeasurable,Score.law_grid,
      ← integral_const_mul]
  have h : Monotone (fun x => t*x) := fun _ _ e => mul_le_mul_of_nonneg_left e ht
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← mul_pow]
  unfold tail
  rw [mul_sub]
  congr 2
  exact Eq.symm ((h.map_max).trans (congrArg₂ max h.map_min (mul_neg t k)))

open Topology

/-- Apply along a base sequence of doublings. -/
theorem late_clip (start : ℕ) (X : ℕ → Score2 L) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hb2 : ∀ n, b (n+1)^2 * 2 = b n ^ 2)
    (hk : 0 < k) (late : Tendsto (fun n => k / b n) atTop atTop)
    (step : ∀ n ≥ start, ∀ r : ℝ, 0 < r → debit (X (n+1)) r ≤ 2 * debit (X n) r)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop,
      let Y := (X n).scale (b n)
      dist (Y.clip (-k) k) Y ≤ 2 * (b n * dist (X n) 0)^2/k + e := by
  have bound (n) (hn : start ≤ n) (r : ℝ) (hr : 0 < r) :
      b n ^ 2 * debit (X n) r ≤ b start ^ 2 * dist ((X start).clip (-r) r) (X start) ^ 2 := by
    induction n,hn using Nat.le_induction with
    | base =>
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sub_le_self _ (by positivity)
    | succ n hn ih =>
      refine (mul_le_mul_of_nonneg_left (step n hn r hr) (sq_nonneg _)).trans ?_
      rw [← mul_assoc,hb2]
      exact ih
  have small : Tendsto (fun n =>
      b start ^ 2 * dist ((X start).clip (-(k / b n)) (k / b n)) (X start) ^ 2) atTop (𝓝 0) := by
    simpa using ((((X start).tendsto_clip_symm.comp late).dist (tendsto_const_nhds (x:=X start))).pow
      2).const_mul (b start ^ 2)
  filter_upwards [eventually_ge_atTop start,
    small.eventually (ge_mem_nhds (show 0 < e^2 by positivity))] with n hn lo
  have d := hb n
  have l := (bound n hn (k / b n) (by positivity)).trans lo
  have c : b n * (k / b n) = k := by field_simp
  rw [debit,mul_sub,← clip_scaled _ _ d.le,c] at l
  dsimp only
  apply le_of_sq_le_sq _ (by positivity)
  refine (sub_le_iff_le_add.mp l).trans ?_
  field_simp
  linear_combination sq_nonneg ((b n * dist (X n) 0)^2) +
    4*e*k * sq_nonneg (b n * dist (X n) 0)

end OAI.NumberTheory.Langlands.BlochKato.Pump
