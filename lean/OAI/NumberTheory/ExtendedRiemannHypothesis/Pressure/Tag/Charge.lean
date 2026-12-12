module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation

/-!
# Local pricing charges
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]

namespace Admissible

variable {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}

omit [Fact p.Prime] in
lemma integral (h : D.Admissible t P H) (r : R) : P.v (D.φ r) ≤ 1 := by
  rw [← h.hot_map]
  exact P.integral r

lemma hot_s (h : D.Admissible t P H) : Real.log (P.v D.s) = D.beta / t := by
  rw [D.log_s, h.hot, beta]
  ring

lemma lt_one (h : D.Admissible t P H) : P.v p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos

lemma coeff_le_one [CharZero K] (h : D.Admissible t P H) (j : ℕ) : P.v (D.coeff j) ≤ 1 :=
  D.av_coeff P.price.ultra h.lt_one j

omit [Fact p.Prime] in
lemma cold (h : D.Admissible t P H) (x : K) : Real.log (H.v x) = 0 := by
  classical
  rw [h.trivial]
  change Real.log (if x = 0 then 0 else 1) = 0
  split <;> simp

end Admissible

/-- Sub-linear cost of inverse diagonal leg factor. -/
theorem log_coeff_bound [CharZero K] (D : LocalData R K p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {P H}, D.Admissible t P H → ∀ j,
      -Real.log (P.v (D.coeff j)) ≤ (ε * j + C) / t := by
  have hpos : 0 < D.c * Real.log p :=
    mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt))
  let ε' := ε / (D.c * Real.log p)
  have hε' : 0 < ε' := div_pos hε hpos
  refine ⟨(2 / ε') * (D.c * Real.log p), mul_pos (by positivity) hpos, ?_⟩
  intro t P H h j
  rw [D.log_coeff P.price.ultra h.lt_one, h.hot, ← mul_div_assoc, mul_neg, neg_div, neg_neg]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  refine (mul_le_mul_of_nonneg_right (defect_le ε' hε' _) hpos.le).trans_eq ?_
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hpos.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
