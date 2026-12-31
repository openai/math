module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Propagating energy plus a penalty for tails

Analytic estimate for a layer of spectral substitutions. The energy
bound per event may lose a multiple of the **square** of a bad-cost,
whose sum (not sum-of-squares) we control. The volume bound lets us
charge for outliers by charging against the entering spill penalty.

Constants are quantified in the order needed. In particular, the
entering penalty factor can be chosen given the leaving one, without
knowing the entering tail threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Finset

/-- Scalar bounds for an event. C is structural, B is fixed after
choosing the recipe precision; H is energy counted after placement
in expectation; b is cost normalized by precision. -/
structure Charge (ρ C B : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℕ) (y : κ → ℕ) (H b : ℝ) : Prop where
  cost : 0 ≤ b
  card : (Fintype.card ι : ℝ) ≤ C
  coarse : H ≤ energy y
  volume : volume y ≤ C * volume x + B
  fine : H ≤ 1.0004 * (ρ * energy x) + C * b^2 + B

private theorem double (a b : ℝ) : (a+b)^2 ≤ 2*a^2 + 2*b^2 := by
  linarith [sq_nonneg (a-b)]

variable {ρ C c' : ℝ}

private theorem pointwise (hr : 0 < ρ) (hC : 0 < C) (hc : 0 ≤ c') :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, 0 < T →
    ∃ T' K : ℝ, 0 < T' ∧ 0 < K ∧
    ∀ B : ℝ, 0 ≤ B → ∃ L : ℝ, 0 ≤ L ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (x : ι → ℕ) (y : κ → ℕ) (H b : ℝ), Charge ρ C B x y H b →
      ∀ U : ℝ, 0 < U →
        H + c' * spill (T' * U^2) y ≤
          (1.0004 * ρ) * score T c U x + K * b * U + L := by
  let r := 1.0004 * ρ
  let D := 2 * C^2 * C
  have hD : 0 < D := by unfold D; positivity
  have hr' : 0 < r := by unfold r; positivity
  let c := (1+c') * D / r
  have hc0 : r * c = (1+c') * D := mul_div_cancel₀ _ hr'.ne'
  refine ⟨c, by unfold c; positivity, fun T ht => ?_⟩
  let T' := D * C * T
  have ht' : 0 < T' := by unfold T'; positivity
  refine ⟨T', C+T', ht', by positivity, fun B hB =>
    ⟨B + (1+c') * (2*B^2), by positivity, ?_⟩⟩
  intro ι κ _ _ x y H b h U hU
  let s := spill (T * U^2) x
  have hs : 0 ≤ s := spill_nonneg ..
  have spillPart : 0 ≤ D * s := by positivity
  have tailE : energy x ≤ s + C * (T * U^2) :=
    (energy_le_spill _ x).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h.card (by positivity)))
  have hsq : volume x ^ 2 ≤ C * energy x :=
    (volume_sq_le _).trans
      (mul_le_mul_of_nonneg_right h.card (energy_nonneg _))
  have coarse : energy y ≤ (D * s + 2 * B^2) + T' * U^2 := by
    calc
      _ ≤ (C * volume x + B)^2 :=
        (energy_le y).trans (pow_le_pow_left₀ (volume_nonneg _) h.volume _)
      _ ≤ 2 * (C * volume x)^2 + 2 * B^2 := double ..
      _ ≤ D * energy x + 2 * B^2 := by
        apply add_le_add _ le_rfl
        rw [mul_pow, ← mul_assoc, show D = 2*C^2*C from rfl, mul_assoc (2*C^2)]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ D * (s + C * (T * U^2)) + 2 * B^2 :=
        add_le_add (mul_le_mul_of_nonneg_left tailE hD.le) le_rfl
      _ = _ := by unfold T'; ring
  have hs' : spill (T' * U^2) y ≤ D * s + 2 * B^2 :=
    spill_le (by positivity) y (by positivity) coarse
  have hb := h.cost
  have hH : H ≤ r * energy x + D*s + (C+T')*b*U + (B + 2*B^2) := by
    rcases le_total b U with hle | hle
    · have err : C*b^2 ≤ (C+T')*b*U := by
        rw [sq, mul_assoc (C+T')]
        exact mul_le_mul (le_add_of_nonneg_right ht'.le)
          (mul_le_mul_of_nonneg_left hle hb) (by positivity) (by positivity)
      apply h.fine.trans
      rw [← mul_assoc]
      exact add_le_add (add_le_add (le_add_of_nonneg_right spillPart) err)
        (le_add_of_nonneg_right (by positivity))
    · have err : T' * U^2 ≤ (C+T')*b*U := by
        rw [sq, mul_assoc (C+T')]
        exact mul_le_mul (le_add_of_nonneg_left hC.le)
          (mul_le_mul_of_nonneg_right hle hU.le) (by positivity) (by positivity)
      apply h.coarse.trans (coarse.trans _)
      linarith only [mul_nonneg hr'.le (energy_nonneg x), err, hB]
  apply (add_le_add hH (mul_le_mul_of_nonneg_left hs' hc)).trans
  apply le_of_eq
  change _ = r * (energy x + c * s) + _ + _
  rw [mul_add r, ← mul_assoc r c, hc0]
  ring

/-- Aggregate charge. `F` and `g` are allowances for input score
and number of events, relative to `A U²` and `A` respectively. -/
theorem charges (hr : 0 < ρ) (hC : 0 < C) (hc : 0 ≤ c') :
    ∃ c : ℝ, 0 ≤ c ∧
    ∀ T F g : ℝ, 0 < T → 0 < F → 0 ≤ g →
    ∃ T' η : ℝ, 0 < T' ∧ 0 < η ∧
    ∀ B : ℝ, 0 ≤ B → ∃ U₀ : ℝ,
    ∀ A U : ℝ, 0 < A → U₀ ≤ U →
      ∀ {I : Type} [Fintype I] {D S : I → Type}
      [∀ i, Fintype (D i)] [∀ i, Fintype (S i)]
      (x : ∀ i, D i → ℕ) (y : ∀ i, S i → ℕ) (H b : I → ℝ),
        (∀ i, Charge ρ C B (x i) (y i) (H i) (b i)) →
        (Fintype.card I : ℝ) ≤ g*A →
        ∑ i, b i ≤ η*A*U →
        ∑ i, score T c U (x i) ≤ F*A*U^2 →
        (∑ i, H i) + c' * (∑ i, spill (T'*U^2) (y i)) ≤ 1.001*ρ*F*A*U^2 := by
  obtain ⟨c, h0, h⟩ := pointwise hr hC hc
  refine ⟨c, h0, fun T F g ht hf hg => ?_⟩
  obtain ⟨T', K, ht', hk, h⟩ := h T ht
  let r := 0.0003 * ρ * F
  have hr' : 0 < r := by unfold r; positivity
  let η := r/K
  have hkη : K*η = r := mul_div_cancel₀ _ hk.ne'
  refine ⟨T', η, ht', div_pos hr' hk, fun B hB => ?_⟩
  obtain ⟨L, hL, h⟩ := h B hB
  refine ⟨max 1 (g*L / r), ?_⟩
  intro A U hA hU I _ D S _ _ x y H b hpoint hcard hb hscore
  obtain ⟨h1, hlarge⟩ := max_le_iff.mp hU
  have hu : 0 < U := zero_lt_one.trans_le h1
  have hcost : K * (∑ i, b i) * U ≤ r*A*U^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb hk.le) hu.le)
    rw [← hkη]
    exact le_of_eq (by ring)
  have hconst : (Fintype.card I : ℝ) * L ≤ r*A*U^2 := by
    calc
      _ ≤ g*A*L := mul_le_mul_of_nonneg_right hcard hL
      _ = g*L*A := by ring
      _ ≤ r*U*A := mul_le_mul_of_nonneg_right ((div_le_iff₀' hr').mp hlarge) hA.le
      _ = r*A*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [h1]) (by positivity)
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ i, ((1.0004 * ρ) * score T c U (x i) + K * b i * U + L) :=
      sum_le_sum fun i _ => h _ _ _ _ (hpoint i) U hu
    _ ≤ (1.0004 * ρ) * (F*A*U^2) + r*A*U^2 + r*A*U^2 := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← sum_mul, ← mul_sum, ← mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hscore (by positivity))
        hcost) hconst
    _ = _ := by unfold r; ring

end OAI.Geometry.Langlands.EF.Shrink.Estimate
