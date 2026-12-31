module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Intersections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.TapePrimes

/-! Well-definedness of B; equivalent order of integrations. -/

public section
noncomputable section
-- Standard ambient hypotheses.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

open Multiplicative
variable [SecondCountableTopology G]
variable (p : Nat.Primes) (μ : Measure G) [IsFiniteMeasure μ]
  (f : Profile G)

lemma integrable_bill_return (j : ℕ+) (z : TimeGroup G) :
    Integrable (fun h => f (z * (ofAdd (logPrime p), h) ^ j.val)) μ := by
  obtain ⟨C,hC⟩ := f.bdd
  exact Integrable.of_bound (f.measurable.comp (by fun_prop)).aestronglyMeasurable C
    (.of_forall fun _ => hC _)

private def term (j : ℕ+) (z : TimeGroup G) (h : G) :=
  scale z * f z * f (z * (ofAdd (logPrime p), h) ^ j.val)

private lemma density (j : ℕ+) :
    billDensity p μ f j = fun z => ∫ h, term p f j z h ∂μ := by
  ext z; unfold term; rw [integral_const_mul]; rfl

private lemma integ (j : ℕ+) :
    Integrable (Function.uncurry (term p f j)) ((kappa G).prod μ) := by
  have hf : Integrable (fun z => scale z * f z) (kappa G) :=
    (f.weight 1).integrable.congr (.of_forall fun z => by simp [scale,weight_apply])
  obtain ⟨C,hC⟩ := f.bdd
  have hm : Measurable (fun x : TimeGroup G × G =>
      f (x.1 * (ofAdd (logPrime p), x.2) ^ j.val)) :=
    f.measurable.comp (by fun_prop)
  exact (hf.comp_fst μ).mul_bdd hm.aestronglyMeasurable (.of_forall fun _ => hC _)

lemma integrable_billDensity (j : ℕ+) : Integrable (billDensity p μ f j) (kappa G) := by
  rw [density]
  exact (integ p μ f j).integral_prod_left

private lemma finitely_many : ∃ s : Finset ℕ+, ∀ j ∉ s, ∀ z h, term p f j z h = 0 := by
  obtain ⟨x,_,C,C0,box⟩ := exists_slab f
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*x)/logPrime p)
  rw [div_lt_iff₀ (logPrime_pos p)] at hn
  have hs : {j : ℕ+ | j.val ≤ n}.Finite :=
    (finite_Iic n).preimage Subtype.val_injective.injOn
  refine ⟨hs.toFinset,?_⟩
  intro j hj z h
  have le : (n : ℝ) ≤ j.val := by
    have : n < j.val := by simpa using hj
    exact_mod_cast this.le
  unfold term
  by_cases e : f z = 0
  · rw [e,mul_zero,zero_mul]
  apply mul_eq_zero_of_right
  by_contra e'
  have pos := (le_slab C0.le).mp box
  have lo := (pos z ((f.nonneg_apply _).lt_of_ne (Ne.symm e))).1.1
  have hi := (pos _ ((f.nonneg_apply _).lt_of_ne (Ne.symm e'))).1.2
  simp at hi
  linarith [mul_le_mul_of_nonneg_right le (logPrime_pos p).le]

lemma finite_billDensity : ∃ s : Finset ℕ+, ∀ j ∉ s, ∀ z, billDensity p μ f j z = 0 := by
  obtain ⟨s,hs⟩ := finitely_many p f
  exact ⟨s,fun j hj z => by simp [density,hs j hj]⟩

lemma bill_eq : bill p μ f = contactLaw p μ f := by
  obtain ⟨s,hs⟩ := finitely_many p f
  have vector (h : G) : contact p h f =
      logPrime p * ∑ j ∈ s, ∫ z, term p f j z h ∂kappa G := by
    change logPrime p * ∑' j, (∫ z, term p f j z h ∂kappa G) = _
    congr 1
    exact tsum_eq_sum (fun j hj => by simp [hs j hj])
  unfold contactLaw bill
  simp_rw [vector,density]
  rw [tsum_eq_sum (s := s),integral_const_mul,integral_finsetSum]
  · simp_rw [fun j => integral_integral_swap (integ p μ f j)]
  · exact fun j _ => (integ p μ f j).integral_prod_right
  · exact fun j hj => by simp [hs j hj]

lemma bill_congr {g : Profile G} (eq : f.toFun =ᵐ[kappa G] g.toFun) :
    bill p μ f = bill p μ g := by
  rw [bill_eq,bill_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change contact p h f = contact p h g
  unfold contact
  congr 1
  apply tsum_congr
  intro j
  apply integral_congr_ae
  have pt := measurePreserving_mul_right (kappa G) ((ofAdd (logPrime p), h) ^ j.val)
  filter_upwards [eq,pt.quasiMeasurePreserving.tendsto_ae.eventually eq] with z h₁ h₂
  rw [h₁,h₂]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
