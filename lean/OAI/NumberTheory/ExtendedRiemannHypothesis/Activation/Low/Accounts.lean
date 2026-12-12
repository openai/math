module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Allowance
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width

/-!
# Low sensor accounts

Envelope allowances for two comparisons, per low signal:

* Cost of installing its sensors (`install`).
* Loss from lowering all its sensors at once (`lower`), used to bound
  archimedean expenses. This uses the angular budget.

We also bound the entropy error per low signal.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-! ### Excess over cell support -/

private def excess (C : Cell) (u : ℝ) (P : Plane) : ℝ :=
  max (u * P 0 - C.support P) 0

private def mass (C : Cell) (u : ℝ) : ℝ :=
  ∫ P, excess C u P ∂angular

section
variable (C : Cell) (u : ℝ)

private lemma excess_nonneg (P : Plane) : 0 ≤ excess C u P :=
  le_max_right _ _

private lemma excess_homog (s : ℝ) (hs : 0 < s) (P : Plane) :
    excess C u (s • P) = s * excess C u P := by
  rw [excess, excess, PiLp.smul_apply, smul_eq_mul, C.homog_support s hs.le,
    mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_left_comm u]

private lemma excess_continuous : Continuous (excess C u) := by
  unfold excess; fun_prop

private lemma mass_nonneg : 0 ≤ mass C u :=
  integral_nonneg (excess_nonneg C u)

private lemma mass_zero : mass C 0 = 0 := by
  have : excess C 0 = fun _ => 0 := by
    ext P
    rw [excess, zero_mul]
    exact max_eq_right (sub_nonpos.mpr (C.support_nonneg_apply P))
  rw [mass, this, integral_zero]

private lemma mass_add {c : ℝ} (hc : 0 ≤ c) :
    mass C (u + c) ≤ mass C u + c := by
  have hi v := (excess_continuous C v).integrable_angular
  have hf : Integrable (fun P : Plane => c * max (P 0) 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  calc
    _ ≤ ∫ P, excess C u P + c * max (P 0) 0 ∂angular := by
      refine integral_mono (hi _) ((hi u).add hf) (fun P => ?_)
      rw [excess, add_mul, add_sub_right_comm]
      exact max_le (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
        (add_nonneg (excess_nonneg ..) (mul_nonneg hc (le_max_right _ _)))
    _ = _ := by
      have hz : ∫ P : Plane, max (P 0) 0 ∂angular = 1 := by
        simpa using integral_posPart_inner_angular axis
      rw [integral_add (hi u) hf, integral_const_mul, hz, mul_one, mass]

private lemma mass_le (hu : 0 ≤ u) : mass C u ≤ u := by
  simpa only [zero_add, mass_zero] using mass_add C 0 hu
end

/-! ### Restricting to widened bands -/

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E : Type} (r : Resolution) (a : Low Q E)
variable {B b : ℝ}

private lemma length_add_nonneg (hB : 0 ≤ B) :
    0 ≤ log Q.q + B * (8 * r.η) := by
  refine add_nonneg (log_nonneg ?_) ?_
  · exact_mod_cast Q.prime_q.one_lt.le
  · have := r.pos; positivity

private lemma allowance {u : ℝ} (hu : 0 ≤ u) (hcard : a.S.card ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ (log Q.q + B * (8 * r.η)) * mass a.cell u ∧
      ∀ (j : r.Index a.S) (P : Plane), 0 ≤ (r.tent a.v_pos j).W (P 0) →
        u * P 0 - a.cell.support P ≤ g P := by
  have hz : ∀ P : Plane, P 0 ≤ 0 → excess a.cell u P = 0 :=
    fun P h => max_eq_right (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hu h).trans (a.cell.support_nonneg_apply P)))
  obtain ⟨g, hg, hi, he, h⟩ := r.widen a.S a.v_pos (excess_continuous ..) (excess_homog _ _)
    (excess_nonneg _ _) hz
  refine ⟨g, hg, hi, ?_, fun j P hp => (le_max_left _ _).trans (h j P hp)⟩
  rw [he, a.fundamental.length]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg a.cell u)
  have := r.pos
  gcongr

/-! ### Installation cost -/

/-- Allowance above support for installing all low sensors on this signal. -/
lemma install (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hv : a.v ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ a.charge + 1 / B ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ a.cell.support P + g P := by
  have hη := r.pos
  have hp := a.v_pos
  have hB := ht.bound_pos
  have hu : 0 ≤ (1 + 4 * r.η) * a.v := by positivity
  obtain ⟨g, hg, hi, he, h⟩ := r.allowance a hu hcard
  refine ⟨g, hg, hi, he.trans ?_, ?_⟩
  · -- Replacing the widened bands and slopes costs ≤ 1/B
    have hm : mass a.cell ((1 + 4 * r.η) * a.v) ≤ mass a.cell a.v + 4 * r.η * B := by
      rw [add_mul, one_mul]
      refine (mass_add a.cell a.v (by positivity)).trans ?_
      gcongr
    let D := B * (8 * r.η)
    calc
      _ ≤ (log Q.q + D) * (mass a.cell a.v + 4 * r.η * B) :=
        mul_le_mul_of_nonneg_left hm (r.length_add_nonneg hB.le)
      _ = a.charge + ((log Q.q + D) * (4 * r.η * B) + D * mass a.cell a.v) := by
        change _ = log Q.q * mass a.cell a.v + _
        ring
      _ ≤ _ := add_le_add_right
        ((add_le_add_right (mul_le_mul_of_nonneg_left ((mass_le _ _ hp.le).trans hv)
          (show 0 ≤ D by unfold D; positivity)) _).trans ht.cost_error) _
  · intro j P
    rcases le_total ((r.tent a.v_pos j).W (P 0)) 0 with hz | hz
    · exact hz.trans (add_nonneg (a.cell.support_nonneg_apply P) (hg P))
    · exact (r.ceiling _ j _).trans (sub_le_iff_le_add'.mp (h j P hz))

/-! ### Paying for a joint intercept shift -/

lemma low_validCut (j : r.Index a.S) :
    (r.tent a.v_pos j).ValidCut (a.s / 2) :=
  r.validCut _ a.s_pos (fun _ => a.s_le) j

/-- If one sensor exceeds support, the excess density at twice the destination
depth has a uniform lower bound there. -/
private lemma double {j : r.Index a.S} {P : Plane}
    (h : a.cell.support P < (r.tent a.v_pos j).W (P 0)) :
    a.s * a.v ≤ 4 * (2 * a.v * P 0 - a.cell.support P) := by
  have h0 := (a.cell.support_nonneg_apply P).trans_lt h
  have hx := lt_of_not_ge fun hx => h0.not_ge ((r.low_validCut a j).nonpos hx)
  have hp := a.v_pos
  have hp' := (half_pos a.s_pos).trans hx
  have hsup : a.cell.support P ≤ 3 / 2 * a.v * P 0 := by
    refine h.le.trans ((r.ceiling _ j _).trans ?_)
    gcongr
    exact r.factor_le
  linarith only [hsup, mul_le_mul_of_nonneg_left hx.le hp.le]

/-- Lost-depth allowance over support and lowered sensors. -/
lemma lower (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) {α : ℝ} (hα : 0 ≤ α) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ α * b ^ 2 * a.budget ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ max (a.cell.support P)
          (((r.tent a.v_pos j).lower (α * (a.h + 3 * b))).W (P 0)) + g P := by
  have hv := a.v_pos
  have hs := a.s_pos
  have hh := a.h_nonneg
  have hb : 0 ≤ b := by linarith only [ht.large]
  let δ := α * (a.h + 3 * b)
  let w := δ * 4 / (a.s * a.v)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨f, hf, hi, he, h⟩ := r.allowance a (show 0 ≤ 2 * a.v by positivity) hcard
  have hn (P) := mul_nonneg hw (hf P)
  refine ⟨fun P => w * f P, hn, hi.const_mul w, ?_, ?_⟩
  · -- Factoring to match the budget
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hw).trans ?_
    let M := mass a.cell (2 * a.v)
    let L := log Q.q + B * (8 * r.η)
    have hM : 0 ≤ M := mass_nonneg ..
    have hL : 0 ≤ L := r.length_add_nonneg ht.bound_pos.le
    have hh' : a.h + 3 * b ≤ 3 * b * (1 + a.h) := by nlinarith only [ht.large, hh]
    calc
      _ ≤ (α * (3 * b * (1 + a.h)) * 4 / (a.s * a.v)) * (L * M) := by
        change (_ * _ * 4 / _) * (L * M) ≤ _
        gcongr
      _ = α * (b * (L * 12)) * a.budget := by
        change _ = _ * ((1 + a.h) / a.s * (M / a.v))
        ring
      _ ≤ _ := by
        rw [sq]
        have := a.budget_nonneg
        gcongr
        exact ht.length
  · intro j P
    rcases lt_or_ge (a.cell.support P) ((r.tent a.v_pos j).W (P 0)) with hsup | hsup
    · have hd : a.s * a.v ≤ 4 * f P :=
        (r.double a hsup).trans (mul_le_mul_of_nonneg_left
          (h j P ((a.cell.support_nonneg_apply P).trans hsup.le)) (by norm_num))
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [Tent.W_lower, max_eq_left hδ]
      rw [← sub_le_iff_le_add', sub_sub_cancel]
      change δ ≤ δ * 4 / (a.s * a.v) * f P
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (le_div_iff₀ (mul_pos hs hv)).mpr (mul_le_mul_of_nonneg_left hd hδ)
    · exact le_add_of_le_of_nonneg (hsup.trans (le_max_left _ _)) (hn P)

/-! ### Entropy error -/

lemma entropy (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hs : a.s⁻¹ ≤ B) :
    4 * (∑ _ : r.Index a.S, exp (-(3 * b)) / (a.s / 2)) ≤ 1 / B := by
  have hc : Fintype.card (r.Index a.S) ≤ log Q.q / r.η ^ 2 + B := by
    rw [← a.fundamental.length]
    exact (r.index_card_le a.S).trans (add_le_add_right hcard _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc]
  refine le_trans ?_ ht.entropy
  have := a.s_pos
  have : 0 ≤ log Q.q / r.η ^ 2 + B := (Nat.cast_nonneg _).trans hc
  gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
