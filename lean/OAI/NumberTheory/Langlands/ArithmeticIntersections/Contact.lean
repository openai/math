module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactDefs

/-!
# Contact and raw form
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma contact_eq (p : Nat.Primes) (y : G) (f : Profile G) :
    contact p y f = ∑' j : ℕ+,
      primeWeight (p, j) * primeCorr f.signal f.signal (p, j) y := by
  rw [contact, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [primeWeight, mul_assoc, primeCorr, mulCorr_real, ← integral_const_mul (Real.exp _),
    ← primeShift_eq (p, j) y]
  simp only
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [Profile.signal_apply, Profile.signal_apply]
  let x := z.1.toAdd
  let t := primeTime (p, j)
  have hx : Real.exp x = Real.exp (-t / 2) * (Real.exp (x/2) * Real.exp ((x+t)/2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  change Real.exp x * _ * _ = _ * (_ * (Real.exp ((x+t)/2) * _))
  rw [hx]
  ring

lemma exists_primeCorr_eq_zero (p : Nat.Primes) (f : Profile G) :
    ∃ t : Finset ℕ+, ∀ j ∉ t, primeCorr f.signal f.signal (p, j) = 0 := by
  have hi : Injective (fun j : ℕ+ => (p, j)) := fun _ _ e => congrArg Prod.snd e
  have ht := (finite_support_primeCorr f.signal.isSignal f.signal.isSignal).preimage hi.injOn
  refine ⟨ht.toFinset, fun j hj => ?_⟩
  by_contra hn
  exact hj (ht.mem_toFinset.mpr hn)

lemma contact_eq_sum {p : Nat.Primes} {f : Profile G} {t : Finset ℕ+}
    (ht : ∀ j ∉ t, primeCorr f.signal f.signal (p, j) = 0) (y) :
    contact p y f = ∑ j ∈ t, primeWeight (p, j) * primeCorr f.signal f.signal (p, j) y := by
  rw [contact_eq]
  exact tsum_eq_sum fun j hj => by simp [ht j hj]

lemma contact_nonneg (p : Nat.Primes) (y : G) (f : Profile G) : 0 ≤ contact p y f :=
  mul_nonneg (logPrime_pos p).le (tsum_nonneg fun _ => integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (scale_pos _).le (f.nonneg _)) (f.nonneg _))

lemma contactLaw_nonneg (p : Nat.Primes) (ν : Measure G) (f : Profile G) :
    0 ≤ contactLaw p ν f := integral_nonneg fun _ => contact_nonneg _ _ _

lemma finite_support_contactLaw (h : Nat.Primes → Measure G) (f : Profile G) :
    (support fun p => contactLaw p (h p) f).Finite := by
  apply ((finite_support_primeCorr f.signal.isSignal f.signal.isSignal).image Prod.fst).subset
  intro p hp
  by_contra hn
  have hz (j) : primeCorr f.signal f.signal (p, j) = 0 := by
    by_contra h
    exact hn ⟨(p,j), h, rfl⟩
  exact hp <| by simp [contactLaw, contact_eq, hz]

variable [SecondCountableTopology G]

lemma integrable_contact (p : Nat.Primes) (ν : Measure G) [IsFiniteMeasure ν] (f : Profile G) :
    Integrable (fun y => contact p y f) ν := by
  obtain ⟨t, ht⟩ := exists_primeCorr_eq_zero p f
  simp_rw [contact_eq_sum ht]
  exact integrable_finsetSum _ fun _ _ =>
    (integrable_primeCorr ν f.signal.isSignal f.signal.isSignal _).const_mul _

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G) [∀ p, IsFiniteMeasure (h p)]

lemma tsum_primeTerm_eq (p : Nat.Primes) (f : Profile G) :
    (∑' j, primeTerm S h f.signal f.signal (p, j)) =
      Sᶜ.indicator (fun p => contactLaw p (h p) f) p := by
  by_cases hp : p ∈ Sᶜ
  · obtain ⟨t, ht⟩ := exists_primeCorr_eq_zero p f
    rw [Set.indicator_of_mem hp, tsum_eq_sum (s := t)
      (fun j hj => primeTerm_eq_zero S h (ht j hj)), contactLaw]
    simp_rw [contact_eq_sum ht]
    rw [integral_finsetSum _ fun j _ =>
      (integrable_primeCorr (h p) f.signal.isSignal f.signal.isSignal _).const_mul _]
    simp only [primeTerm, Set.indicator_of_mem hp, integral_const_mul]
  · simp only [primeTerm, Set.indicator_of_notMem hp, zero_mul, tsum_zero]

omit [SecondCountableTopology G] in
lemma poleMoment_neg_signal (f : Profile G) :
    poleMoment f.signal (-1/2) = f.mass := by
  simp [-one_div, one_div_mul_eq_div, poleMoment, Profile.mass, neg_div, ← Real.exp_add,
    mul_right_comm (Real.exp _) (f _)]

omit [SecondCountableTopology G] in
lemma poleMoment_pos_signal (f : Profile G) :
    poleMoment f.signal (1/2) = f.moment := by
  simp [-one_div, one_div_mul_eq_div, poleMoment, Profile.moment,
    mul_right_comm (Real.exp _) (f _), ← Real.exp_add]

lemma rawForward_signal (f : Profile G) :
    rawForward S h f.signal f.signal =
      f.mass * f.moment - ∑' p, Sᶜ.indicator (fun p => contactLaw p (h p) f) p := by
  rw [rawForward_eq S h f.signal.isSignal f.signal.isSignal, poleMoment_neg_signal,
    poleMoment_pos_signal, (summable_primeTerm S h f.signal.isSignal f.signal.isSignal).tsum_prod]
  simp_rw [tsum_primeTerm_eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
