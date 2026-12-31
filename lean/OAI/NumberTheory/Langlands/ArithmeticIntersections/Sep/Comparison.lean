module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blend

/-!
# Successive scales and Busemann comparison

SP 4.54. Jump between local and geometric steps with summable geometric error;
after blowup at the origin on each sheet, Busemann values differ on the two
sheets by at most the cost, with geometric Busemann affine in the test speed.
Scalar lemma (`Comparison.bill`).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology

/-- Hypotheses on Busemann values as scalar functions along a test ray. -/
structure Comparison (B : Step → ℝ → ℝ) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  secant (i) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    B i u / u ≤ B i v / v
  down (i) {u : ℝ} (hu : 0 < u) : B (.loc i) u ≤ B (.geo i) u
  up (i) {u : ℝ} (hu : 0 < u) :
    B (.geo (i+1)) u ≤ B (.loc i) u + Step.rate i * k

namespace Step

lemma tendsto_rate : Tendsto rate atTop (𝓝 0) := by
  have h : Tendsto (fun i => (i+2).factorial) atTop atTop :=
    tendsto_atTop_mono' _ (.of_forall fun _ => Nat.self_le_factorial _) (tendsto_add_atTop_nat 2)
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h)

lemma rate_succ (i : ℕ) :
    rate (i+1) = ((↑(i+3 : ℕ) : ℝ))⁻¹ * rate i := by
  change ((↑((i+2)+1).factorial : ℝ))⁻¹ = _
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  rfl

lemma tendsto_rate_ratio : Tendsto (fun i => rate (i+1) / rate i) atTop (𝓝 0) := by
  have h : Tendsto (fun i => ((↑(i+3 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine h.congr' (.of_forall fun i => ?_)
  beta_reduce
  rw [rate_succ, mul_div_cancel_right₀ _ (rate_pos i).ne']

lemma twice_rate_succ_le (i : ℕ) : 2 * rate (i+1) ≤ rate i := by
  rw [rate_succ, ← mul_assoc]
  apply mul_le_of_le_one_left (rate_pos i).le
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast (show 2 ≤ i+3 by omega)

end Step

namespace Comparison
variable {B : Step → ℝ → ℝ} {k : ℝ}


lemma tail (H : Comparison B k) {i j : ℕ} (hij : i ≤ j) {v : ℝ} (hv : 0 < v) :
    B (.geo j) v ≤ B (.geo i) v + 2 * Step.rate i * k := by
  have h : Antitone (fun l => B (.geo l) v + 2 * Step.rate l * k) := by
    refine antitone_nat_of_succ_le (fun l => ?_)
    have hstep := mul_le_mul_of_nonneg_right (Step.twice_rate_succ_le l) H.nonneg
    linarith [H.down l hv, H.up l hv]
  exact (le_add_of_nonneg_right
    (mul_nonneg (by have := Step.rate_pos j; positivity) H.nonneg)).trans (h hij)

/-- Compare rescaled Busemann limits with the same tests. -/
theorem bill (H : Comparison B k) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {G L : ℝ → ℝ}
    (hG : ∀ t : ℝ, 0 < t → Tendsto
      (fun i => B (.geo (i+1)) (Step.rate i * t) / Step.rate i) l (𝓝 (G t)))
    (hL : ∀ t : ℝ, 0 < t → Tendsto
      (fun i => B (.loc i) (Step.rate i * t) / Step.rate i) l (𝓝 (L t))) :
    ∀ t : ℝ, 0 < t → G t = t * G 1 ∧ L t ≤ G t ∧ G t ≤ L t + k := by

  have dominance {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
      max (L s / s) (G s / s) ≤ G t / t := by
    have he : Tendsto (fun i => (Step.rate (i+1) / Step.rate i) * (2 * k / t)) l (𝓝 0) := by
      simpa using (Step.tendsto_rate_ratio.mono_left hl).mul_const (2 * k / t)
    have htlim := ((hG _ ht).div_const t).add he
    rw [add_zero] at htlim
    refine ge_of_tendsto htlim (.of_forall fun i => ?_)
    -- Freeze the argument λᵢt while sending j→∞.
    refine le_of_tendsto (((hL _ hs).div_const s).max ((hG _ hs).div_const s)) ?_
    have hz : Tendsto (fun j => Step.rate j * s) l (𝓝 0) := by
      simpa using (Step.tendsto_rate.mono_left hl).mul_const s
    have ht' := mul_pos (Step.rate_pos i) ht
    filter_upwards [hl (eventually_ge_atTop (i+1)), hz.eventually (ge_mem_nhds ht')]
      with j hij hjs
    simp only [div_div]
    have hs' := mul_pos (Step.rate_pos j) hs
    let Z := Step.rate i * t
    calc
      _ ≤ (B (.geo (i+1)) Z + 2 * Step.rate (i+1) * k) / Z := by
        apply max_le
        · exact (H.secant _ hs' hjs).trans (div_le_div_of_nonneg_right
            ((H.down _ ht').trans (H.tail hij ht')) ht'.le)
        · exact (H.secant _ hs' hjs).trans (div_le_div_of_nonneg_right
            (H.tail (hij.trans j.le_succ) ht') ht'.le)
      _ = _ := by dsimp only [Z]; ring
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · have hl := (max_le_iff.mp (dominance ht zero_lt_one)).2
    have hr := (max_le_iff.mp (dominance zero_lt_one ht)).2
    rw [div_one] at hl hr
    rw [mul_comm]
    exact (div_eq_iff ht.ne').mp (le_antisymm hl hr)
  · exact (div_le_div_iff_of_pos_right ht).mp (max_le_iff.mp (dominance ht ht)).1
  · refine le_of_tendsto_of_tendsto (hG t ht) ((hL t ht).add_const k) ?_
    refine .of_forall fun i => ?_
    have h := H.up i (mul_pos (Step.rate_pos i) ht)
    simpa [add_div, (Step.rate_pos i).ne'] using div_le_div_of_nonneg_right h (Step.rate_pos i).le

end Comparison
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
