module

public import OAI.MeasureTheory.Langlands.MeasureCentralization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
import Mathlib.MeasureTheory.Integral.Average

/-!
# The averaged mixed inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory MeasureTheory.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Simultaneous label translation. -/
def labelRight (f : TimeGroup G → ℝ) (k : G) (z : TimeGroup G) : ℝ :=
  f (z * (1, k⁻¹))

variable {f g : TimeGroup G → ℝ}

omit [CompactSpace G] in
lemma isSignal_labelRight (hf : IsSignal f) (k) : IsSignal (labelRight f k) :=
  hf.comp_homeomorph (Homeomorph.mulRight _)

lemma poleMoment_labelRight (f : TimeGroup G → ℝ) (k : G) (a) :
    poleMoment (labelRight f k) a = poleMoment f a := by
  unfold poleMoment labelRight
  conv_rhs => rw [← integral_mul_right_eq_self _ ((1, k⁻¹) : TimeGroup G)]
  simp only [Prod.fst_mul, mul_one]

lemma primeCorr_labelRight (f g : TimeGroup G → ℝ) (k : G) (q y) :
    primeCorr (labelRight f k) (labelRight g k) q y = primeCorr f g q (k * y * k⁻¹) := by
  unfold primeCorr labelRight
  rw [mulCorr_mul_right]
  congr 1
  ext <;> simp [primeShift]

variable [SecondCountableTopology G] (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
  [∀ p, IsFiniteMeasure (h p)]

lemma integral_rawForward_labelRight (hf : IsSignal f) (hg : IsSignal g) :
    Integrable (fun k => rawForward S h (labelRight f k) (labelRight g k)) (haarProb G) ∧
      ∫ k, rawForward S h (labelRight f k) (labelRight g k) ∂haarProb G =
        rawForward S (fun p => centralize (h p)) f g := by
  let t := (finite_support_primeCorr hf hg).toFinset
  have ht (q) (hq : q ∉ t) : primeCorr f g q = 0 := by
    by_contra hn
    exact hq ((Set.Finite.mem_toFinset _).mpr hn)
  let c := poleMoment f (-1/2) * poleMoment g (1/2)
  let r (q) (k : G) := primeTerm S h (labelRight f k) (labelRight g k) q
  have eq (k : G) :
      rawForward S h (labelRight f k) (labelRight g k) = c - ∑ q ∈ t, r q k := by
    rw [rawForward_eq _ _ (isSignal_labelRight hf _) (isSignal_labelRight hg _),
      poleMoment_labelRight, poleMoment_labelRight, tsum_eq_sum (s := t)]
    intro q hq
    simp [primeTerm, primeCorr_labelRight, ht q hq]
  have hr (q) : Integrable (r q) (haarProb G) := by
    simp only [r, primeTerm, primeCorr_labelRight]
    have hi := integrable_prod_centralize (integrable_primeCorr (centralize (h q.1)) hf hg q)
    rw [prodOrZero_eq_prod] at hi
    exact hi.integral_prod_left.const_mul _
  have hr' : Integrable (fun k => ∑ q ∈ t, r q k) (haarProb G) :=
    integrable_finsetSum _ fun _ _ => hr _
  simp_rw [eq]
  refine ⟨(integrable_const _).sub hr', ?_⟩
  rw [integral_sub (integrable_const _) hr', integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun _ _ => hr _), rawForward_eq _ _ hf hg,
    tsum_eq_sum (fun q hq => primeTerm_eq_zero _ _ (ht q hq))]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [r, primeTerm, primeCorr_labelRight, integral_const_mul]
  rw [integral_centralize (integrable_primeCorr _ hf hg q)]

open scoped ENNReal

variable {S h}

lemma HasMixed.centralize {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    (hm : HasMixed (kappa G) E (rawCross S h))
    (hr : ∀ {f}, IsSignal f → 0 ≤ f → ∀ z, E (fun x => f (x * z)) = E f) :
    HasMixed (kappa G) E (rawCross S (fun p => Langlands.centralize (h p))) := by
  intro w u v hw hu hv hw0 hu0 hv0 hd
  obtain ⟨h₁, e₁⟩ := integral_rawForward_labelRight S h hu hv
  obtain ⟨h₂, e₂⟩ := integral_rawForward_labelRight S h hv hu
  obtain ⟨k, hk⟩ : ∃ k, rawCross S h (labelRight u k) (labelRight v k) ≤
      rawCross S (fun p => Langlands.centralize (h p)) u v := by
    simpa only [Pi.add_apply, integral_add h₁ h₂, e₁, e₂, rawCross] using
      exists_le_integral (h₁.add h₂)
  refine le_trans ?_ (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hk))
  let z : TimeGroup G := (1, k⁻¹)
  rw [← hr hw hw0 z, ← hr (hw.add hu) (add_nonneg hw0 hu0) z,
    ← hr (hw.add hv) (add_nonneg hw0 hv0) z,
    ← hr ((hw.add hu).add hv) (add_nonneg (add_nonneg hw0 hu0) hv0) z]
  refine hm (isSignal_labelRight hw k) (isSignal_labelRight hu k) (isSignal_labelRight hv k)
    (fun x => hw0 (x * z)) (fun x => hu0 (x * z)) (fun x => hv0 (x * z)) ?_
  exact (measurePreserving_mul_right (kappa G) z).quasiMeasurePreserving.tendsto_ae.eventually hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections
