module
public import OAI.NumberTheory.HeckeWeil.T.Parity.Upper
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Close

/-!
# Arithmetic forces exact thermal diagonal rates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open MeasureTheory Filter Topology
open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

open Cloud

variable [DecidableEq E] [Nonempty I] (ha : Anchor H) (h : Climate μ) (x : I → E)

/-- Target binary GHZ price. -/
def target (k : ∀ v : Place K, Coeff v) (ht : 0 < t) (x : I → E) (v : Place K) :=
  (width (Finset.univ.image x) + ((k v).tariff ht).c) * Real.log 2

omit [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)] in
lemma real_le_target (v : Place K) (q : Cloud H k ht) :
    (q v).val.real (oneRow x) delta ≤ target k ht x v := by
  rw [one_real x (q v).property.rules, target]
  exact mul_le_mul_of_nonneg_right
    ((q v).property.fair.rate (q v).property.rules (Finset.univ_nonempty.image _))
    (Real.log_pos (by norm_num)).le

include h in
lemma expected_le_target (v : Place K) : expected μ x v ≤ target k ht x v := by
  have := h.prob
  simpa [expected] using integral_mono (integrable_real μ v (oneRow x) delta)
    (integrable_const _) (real_le_target x v)

omit [Nonempty I] in
lemma tendsto_ratio : Tendsto (ratio I) atTop (𝓝 1) := by
  unfold ratio
  simpa [Cell, Nat.card_fun, div_pow] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow (Nat.card I)

include ha h

lemma balance (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s) :
    0 ≤ ∑ v ∈ s, v.weight * (expected μ x v - target k ht x v) := by
  let u (v : Place K) (n : ℕ) := expected μ x v - (width (Finset.univ.image x) +
    ((k v).tariff ht).c * ratio I n) * Real.log 2
  have lim (v : Place K) : Tendsto (u v) atTop (𝓝 (expected μ x v - target k ht x v)) := by
    unfold target
    nth_rw 1 [← mul_one ((k v).tariff ht).c]
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.add
      (tendsto_const_nhds.mul tendsto_ratio)).mul tendsto_const_nhds)
  refine ge_of_tendsto' (tendsto_finsetSum s (fun v _ => (lim v).const_mul v.weight)) fun n => ?_
  refine le_trans ?_ (Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (probe_gain (n := n) h x v ha) v.weight_pos.le))
  rw [Finset.sum_congr rfl (fun _ _ => (mul_div_assoc ..).symm), ← Finset.sum_div]
  exact div_nonneg (h.integral _ probe_ne probe_int s hs) (by positivity)

lemma eq_target (v : Place K) : expected μ x v = target k ht x v := by
  let s := insert v (Finset.univ.image Place.inf)
  have u (w : Place K) (_ : w ∈ s) :
      w.weight * (expected μ x w - target k ht x w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos w.weight_pos.le (sub_nonpos.mpr (expected_le_target h x w))
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos u).mp
    ((Finset.sum_nonpos u).antisymm (balance ha h x s (by simp [s]))) v
    (Finset.mem_insert_self ..))).resolve_left v.weight_pos.ne')

lemma rate_target {q} (hq : q ∈ μ.support) (v : Place K) :
    (q v).val.rate (Finset.univ.image x) = width (Finset.univ.image x) + ((k v).tariff ht).c := by
  have := h.prob
  rw [← mul_left_inj' (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne',
    ← one_real x (q v).property.rules]
  let f (q : Cloud H k ht) := target k ht x v - (q v).val.real (oneRow x) delta
  suffices f q = 0 from (sub_eq_zero.mp this).symm
  have hi := integrable_real μ v (oneRow x) delta
  have hc : Continuous f := continuous_const.sub (real_continuous ..)
  refine Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) ?_ hq
  refine (integral_eq_zero_iff_of_nonneg (f := f)
    (fun z => sub_nonneg.mpr (real_le_target x v z)) ((integrable_const _).sub hi)).mp ?_
  unfold f
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, ← expected, eq_target ha h, sub_self]

omit [DecidableEq E] in
theorem correct : Correct μ := by
  intro q hq v s hs
  have := hs.to_subtype
  simpa using rate_target ha h (Subtype.val : s → E) hq v

end Parity

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

/-- Anchor implies thermal data; Borel on whole product with product
**topology** (as opposed to product measurable structure). -/
theorem Anchor.thermal {H : ExactPrice E K} (ha : Anchor H)
    (k : ∀ v : Place K, Coeff v) {t : ℝ} (ht : 0 < t)
    (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb) :
    Nonempty (Thermal H k ht) := by
  let := borel (Cloud H k ht)
  have : BorelSpace (Cloud H k ht) := ⟨rfl⟩
  obtain ⟨μ, h⟩ := Cloud.exists_climate (ht := ht) ha hd
  exact (Parity.correct ha h).thermal h

end OAI.NumberTheory.HeckeWeil.T
