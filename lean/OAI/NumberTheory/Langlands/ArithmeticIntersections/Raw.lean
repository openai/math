module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed
public import OAI.Analysis.Langlands.Corr
public import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Bilinearity of the raw form
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands Langlands

open Multiplicative Langlands.TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "Q" => Nat.Primes × ℕ+

/-- Prime shift on the time group. -/
def primeShift (q : Q) (g : G) : TimeGroup G := (ofAdd (primeTime q), g ^ q.2.val)

/-- Prime return correlation. -/
def primeCorr (f g : TimeGroup G → ℝ) (q : Q) (y : G) : ℝ :=
  mulCorr (kappa G) f g (primeShift q y)

/-- Exponential moment. -/
def poleMoment (f : TimeGroup G → ℝ) (a : ℝ) : ℝ :=
  ∫ z, f z * Real.exp (a * z.1.toAdd) ∂kappa G

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

/-- Weighted return term of the raw prime sum. -/
def primeTerm (f g : TimeGroup G → ℝ) (q : Q) : ℝ :=
  (Sᶜ.indicator (fun _ => primeWeight q) q.1) *
    ∫ y, primeCorr f g q y ∂h q.1

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
@[fun_prop]
lemma continuous_primeShift (q : Q) : Continuous (primeShift (G := G) q) := by
  unfold primeShift; fun_prop

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
lemma primeShift_eq (q : Q) (y : G) :
    primeShift q y = (ofAdd (logPrime q.1), y) ^ q.2.val := by
  simp [primeShift, primeTime, Prod.pow_def, ← nsmul_eq_mul]

variable {f g f' g' : TimeGroup G → ℝ}

lemma primeCorr_eq_zero (q : Q)
    (h : ∀ z ∈ support f, ∀ z' ∈ support g, z.1.toAdd + primeTime q ≠ z'.1.toAdd) :
    primeCorr f g q = 0 := by
  funext y
  simp only [primeCorr, mulCorr_real]
  have hn (z : TimeGroup G) : f z * g (z * primeShift q y) = 0 := by
    rw [mul_eq_zero]
    by_contra! hn
    exact h _ hn.1 _ hn.2 rfl
  simp [hn]

lemma primeCorr_eq_zero_of_bound {a b : ℝ}
    (hf : ∀ z ∈ support f, a ≤ z.1.toAdd) (hg : ∀ z ∈ support g, z.1.toAdd ≤ b)
    {q : Q} (hq : b - a < primeTime q) :
    primeCorr f g q = 0 := by
  apply primeCorr_eq_zero
  intro z hz z' hz'
  linarith [hf z hz, hg z' hz']

lemma finite_support_primeCorr (hf : IsSignal f) (hg : IsSignal g) :
    (support (primeCorr f g)).Finite := by
  obtain ⟨a, ha⟩ := (hf.hasCompactSupport.isCompact.image continuous_fst.toAdd).bddBelow
  obtain ⟨b, hb⟩ := (hg.hasCompactSupport.isCompact.image continuous_fst.toAdd).bddAbove
  apply (finite_primeTime_le (b - a)).subset
  intro q hq
  by_contra! hn
  exact hq <| primeCorr_eq_zero_of_bound (fun z hz => ha ⟨z, subset_closure hz, rfl⟩)
    (fun z hz => hb ⟨z, subset_closure hz, rfl⟩) (not_le.mp hn)

lemma primeTerm_eq_zero {q} (hq : primeCorr f g q = 0) :
    primeTerm S h f g q = 0 := by
  simp [primeTerm, hq]

lemma finite_support_primeTerm (hf : IsSignal f) (hg : IsSignal g) :
    (support (primeTerm S h f g)).Finite :=
  (finite_support_primeCorr hf hg).subset fun _ hq hn => hq (primeTerm_eq_zero _ _ hn)

lemma summable_primeTerm (hf : IsSignal f) (hg : IsSignal g) :
    Summable (primeTerm S h f g) :=
  summable_of_hasFiniteSupport (finite_support_primeTerm _ _ hf hg)

lemma poleMoment_add (hf : IsSignal f) (hg : IsSignal g) (a) :
    poleMoment (f + g) a = poleMoment f a + poleMoment g a := by
  simp only [poleMoment, Pi.add_apply, add_mul]
  exact integral_add (hf.mul_continuous (by fun_prop)).integrable
    (hg.mul_continuous (by fun_prop)).integrable

lemma poleMoment_smul (c : ℝ) (f : TimeGroup G → ℝ) (a) :
    poleMoment (c • f) a = c * poleMoment f a := by
  simp [poleMoment, mul_assoc, integral_const_mul]

@[simp]
lemma rawForward_zero_left (f : TimeGroup G → ℝ) : rawForward S h 0 f = 0 := by
  simp [rawForward]

@[simp]
lemma rawForward_zero_right (f : TimeGroup G → ℝ) : rawForward S h f 0 = 0 := by
  simp [rawForward]

lemma rawForward_smul_left (c : ℝ) (f g : TimeGroup G → ℝ) :
    rawForward S h (c • f) g = c * rawForward S h f g := by
  simp only [rawForward, Pi.smul_apply, smul_eq_mul, mul_assoc c, integral_const_mul,
    ← mul_left_comm c, tsum_mul_left, mul_sub]

lemma rawForward_smul_right (c : ℝ) (f g : TimeGroup G → ℝ) :
    rawForward S h f (c • g) = c * rawForward S h f g := by
  simp only [rawForward, Pi.smul_apply, smul_eq_mul, mul_assoc c, integral_const_mul,
    ← mul_left_comm c, tsum_mul_left, mul_sub]

lemma poleMoment_congr (ha : f =ᵐ[kappa G] g) (a) : poleMoment f a = poleMoment g a :=
  integral_congr_ae <| ha.mul (EventuallyEq.refl _ _)

variable [SecondCountableTopology G]

lemma integrable_primeCorr (ν : Measure G) [IsFiniteMeasure ν]
    (hf : IsSignal f) (hg : IsSignal g) (q) :
    Integrable (primeCorr f g q) ν :=
  integrable_mulCorr_comp (kappa G) ν hf hg (continuous_primeShift q).measurable

variable [∀ p, IsFiniteMeasure (h p)]

lemma rawForward_eq (hf : IsSignal f) (hg : IsSignal g) :
    rawForward S h f g =
      poleMoment f (-1/2) * poleMoment g (1/2) - ∑' q, primeTerm S h f g q := by
  simp only [rawForward, poleMoment, neg_div, neg_mul, one_div_mul_eq_div]
  congr 1
  apply tsum_congr
  intro q
  rw [primeTerm]
  congr 1
  exact (integral_mulCorr _ _ hf hg (continuous_primeShift q).measurable).symm

lemma rawForward_congr (hf : IsSignal f) (hg : IsSignal g)
    (hf' : IsSignal f') (hg' : IsSignal g')
    (hff : f =ᵐ[kappa G] f') (hgg : g =ᵐ[kappa G] g') :
    rawForward S h f g = rawForward S h f' g' := by
  rw [rawForward_eq S h hf hg, rawForward_eq S h hf' hg',
    poleMoment_congr hff, poleMoment_congr hgg]
  simp only [primeTerm, primeCorr, mulCorr_congr hff hgg]

lemma primeTerm_add_left (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) (q) :
    primeTerm S h (f + f') g q = primeTerm S h f g q + primeTerm S h f' g q := by
  rw [primeTerm, primeTerm, primeTerm, ← mul_add, ← integral_add
    (integrable_primeCorr _ hf hg _) (integrable_primeCorr _ hf' hg _)]
  simp only [primeCorr, mulCorr_add_left _ hf hf' hg, Pi.add_apply]

lemma primeTerm_add_right (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') (q) :
    primeTerm S h f (g + g') q = primeTerm S h f g q + primeTerm S h f g' q := by
  rw [primeTerm, primeTerm, primeTerm, ← mul_add, ← integral_add
    (integrable_primeCorr _ hf hg _) (integrable_primeCorr _ hf hg' _)]
  simp only [primeCorr, mulCorr_add_right _ hf hg hg', Pi.add_apply]

lemma rawForward_add_left (hf : IsSignal f) (hf' : IsSignal f') (hg : IsSignal g) :
    rawForward S h (f + f') g = rawForward S h f g + rawForward S h f' g := by
  rw [rawForward_eq _ _ (hf.add hf') hg, rawForward_eq _ _ hf hg, rawForward_eq _ _ hf' hg,
    poleMoment_add hf hf']
  simp_rw [primeTerm_add_left _ _ hf hf' hg]
  rw [(summable_primeTerm S h hf hg).tsum_add (summable_primeTerm _ _ hf' hg)]
  ring

lemma rawForward_add_right (hf : IsSignal f) (hg : IsSignal g) (hg' : IsSignal g') :
    rawForward S h f (g + g') = rawForward S h f g + rawForward S h f g' := by
  rw [rawForward_eq _ _ hf (hg.add hg'), rawForward_eq _ _ hf hg, rawForward_eq _ _ hf hg',
    poleMoment_add hg hg']
  simp_rw [primeTerm_add_right _ _ hf hg hg']
  rw [(summable_primeTerm S h hf hg).tsum_add (summable_primeTerm _ _ hf hg')]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections
