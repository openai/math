module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw

/-!
# Prime kernel with labels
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

/-- Symmetric prime term. -/
def rawKernelTerm (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (F : TimeGroup G → ℂ) (q : Q) : ℂ :=
  (Sᶜ.indicator (fun _ => primeWeight q) q.1 : ℝ) *
    ((∫ y, F (primeShift q y) ∂h q.1) + ∫ y, F ((primeShift q y)⁻¹) ∂h q.1)

/-- Time-side prime distribution, with pole subtraction sign convention as in
`timeKernel`: positive pole and negative primes. -/
def rawKernel (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (F : TimeGroup G → ℂ) : ℂ :=
  (∫ z, ((Real.exp (z.1.toAdd / 2) + Real.exp (-z.1.toAdd / 2) : ℝ) : ℂ) * F z ∂kappa G)
  - ∑' q, rawKernelTerm S h F q

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G) {F G' : TimeGroup G → ℂ}

@[simp] lemma rawKernel_zero : rawKernel S h 0 = 0 := by
  simp [rawKernel, rawKernelTerm]

lemma rawKernel_smul (F : TimeGroup G → ℂ) (c : ℂ) :
    rawKernel S h (c • F) = c * rawKernel S h F := by
  simp only [rawKernel, rawKernelTerm, Pi.smul_apply, smul_eq_mul, ← mul_left_comm c,
    integral_const_mul, ← mul_add c, tsum_mul_left, ← mul_sub]

lemma rawKernel_conj (F : TimeGroup G → ℂ) :
    rawKernel S h (fun z => conj (F z)) = conj (rawKernel S h F) := by
  simp only [rawKernel, rawKernelTerm, map_sub, ← integral_conj, Complex.conj_tsum,
    map_mul, Complex.conj_ofReal, map_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma rawKernelTerm_eq_zero {a : ℝ}
    (hf : ∀ z ∈ support F, |z.1.toAdd| ≤ a) {q : Q} (hq : a < primeTime q) :
    rawKernelTerm S h F q = 0 := by
  have h₁ (y : G) : F (primeShift q y) = 0 := by
    by_contra hn
    exact hq.not_ge ((le_abs_self _).trans (hf _ hn))
  have h₂ (y : G) : F ((primeShift q y)⁻¹) = 0 := by
    by_contra hn
    have : |- primeTime q| ≤ a := hf _ hn
    exact hq.not_ge ((le_abs_self _).trans ((abs_neg _).symm.le.trans this))
  simp [rawKernelTerm, h₁, h₂]

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma finite_support_rawKernelTerm (hf : HasCompactSupport F) :
    (support (rawKernelTerm S h F)).Finite := by
  obtain ⟨a, ha⟩ := (hf.isCompact.image continuous_fst.toAdd.abs).bddAbove
  refine (finite_primeTime_le a).subset fun q hq => ?_
  by_contra hn
  exact hq (rawKernelTerm_eq_zero _ _ (fun _ hz => ha ⟨_, subset_closure hz, rfl⟩) (not_le.mp hn))

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma summable_rawKernelTerm (hf : HasCompactSupport F) : Summable (rawKernelTerm S h F) :=
  summable_of_hasFiniteSupport (finite_support_rawKernelTerm S h hf)

variable [∀ p, IsFiniteMeasure (h p)]

lemma rawKernel_add (hf : IsSignal F) (hg : IsSignal G') :
    rawKernel S h (F + G') = rawKernel S h F + rawKernel S h G' := by
  have hi {f : TimeGroup G → ℂ} (hf : IsSignal f) {p} {a : G → TimeGroup G}
      (ha : Continuous a) : Integrable (fun y => f (a y)) (h p) := by
    obtain ⟨C, hC⟩ := hf.bdd
    exact Integrable.of_bound (hf.measurable.comp ha.measurable).aestronglyMeasurable C
      (.of_forall fun _ => hC _)
  unfold rawKernel
  simp only [Pi.add_apply, mul_add]
  rw [integral_add, sub_add_sub_comm,
    ← (summable_rawKernelTerm S h hf.hasCompactSupport).tsum_add
      (summable_rawKernelTerm S h hg.hasCompactSupport)]
  · congr 1
    apply tsum_congr
    intro q
    simp only [rawKernelTerm, Pi.add_apply, ← mul_add]
    have hinv : Continuous (fun y : G => (primeShift q y)⁻¹) := by fun_prop
    rw [integral_add (hi hf (continuous_primeShift q)) (hi hg (continuous_primeShift q)),
      integral_add (hi hf hinv) (hi hg hinv), add_add_add_comm]
  · exact (hf.continuous_mul (by fun_prop)).integrable
  · exact (hg.continuous_mul (by fun_prop)).integrable

lemma rawKernel_sum {ι : Type*} {t : Finset ι} {f : ι → TimeGroup G → ℂ}
    (hf : ∀ i ∈ t, IsSignal (f i)) :
    rawKernel S h (∑ i ∈ t, f i) = ∑ i ∈ t, rawKernel S h (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf' := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      rawKernel_add _ _ (hf i (Finset.mem_insert_self ..)) (IsSignal.sum hf'), ih hf']

end OAI.NumberTheory.Langlands.ArithmeticIntersections
