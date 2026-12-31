module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Prime returns and aperture

Here only unramified primes are used. We put both signs of pitch
into a single overlap value at each finite place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands
open _root_.MeasureTheory Filter Function Real Multiplicative TimeGroup

/-- Add up both signs of pitch. -/
lemma hasSum_pitches {f : ℤ → ℝ} {s} (hf : HasSum f s) :
    HasSum (fun k : ℕ+ => f k.val + f (-k.val)) (s - f 0) := by
  rw [hasSum_pnat_iff_hasSum_succ (f := fun k => f k + f (-k)),
    hasSum_nat_add_iff (f := fun k => f k + f (-k))]
  simpa [← add_assoc] using hf.nat_add_neg

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K) (a b : Profile Gal(K/ℚ))

local notation "G" => Gal(K/ℚ)

/-- One pitch row. -/
def overRow (j : ℤ) :=
  ∑ g : G, ∫ x, hopBill v a b (j,g) x ∂kappa G

lemma hasSum_overRow : HasSum (overRow v a b) (overlap v a b) :=
  (hasSum_hopBill v a b).prod_fiberwise (fun _ => hasSum_fintype _)

lemma overRow_neg (j : ℤ) :
    overRow v a b (-j) = overRow v b a j := by
  rw [overRow, overRow, ← Equiv.sum_comp (Equiv.inv G)]
  exact Finset.sum_congr rfl fun g _ => by rw [integral_hopBill_swap]; simp

lemma overRow_corr (j : ℤ) :
    overRow v a b j = ∑ g : G,
      coeff v j 1 g * exp (-(j * logPrime v.p) / 2) *
        mulCorr (kappa G) a.signal b.signal (hop v (j,g)) := by
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mulCorr, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [hopBill, contact_hop]
  simp [hop]
  rw [show exp x.1.toAdd =
      exp (-(j * logPrime v.p) / 2) * exp (x.1.toAdd / 2) * exp ((x.1.toAdd + j * logPrime v.p) / 2) by
    rw [← exp_add, ← exp_add]; congr 1; ring]
  ring

lemma coeff_zero_unram (hv : v.ramIdx ℚ = 1) (g h : G) : coeff v 0 g h = 0 := by
  by_cases e : g = h
  · exact e ▸ coeff_self v g
  · apply coeff_off
    simpa [matched_unram hv] using Ne.symm e

lemma overRow_unram (hv : v.ramIdx ℚ = 1) (k : ℕ+) :
    overRow v a b k.val =
      primeWeight (v.p,k) * primeCorr a.signal b.signal (v.p,k) (v.arFrob ℚ) := by
  let g := v.arFrob ℚ ^ k.val
  have hm : Matched v k.val 1 g := (matched_unram hv).mpr (by simp [g])
  rw [overRow_corr, Finset.sum_eq_single g, hm.coeff_pos_shift (by exact_mod_cast k.2)]
  · simp [hv, primeWeight,primeCorr,primeShift,primeTime,hop,g]
  · intro h _ he
    rw [coeff_off, zero_mul,zero_mul]
    simpa only [matched_unram hv,one_mul,zpow_natCast] using he
  · simp

lemma integral_frobLaw (p : Nat.Primes) (f : G → ℝ) :
    ∫ g, f g ∂frobLaw K p = ∑ w : AbovePrime K p, w.val.toPlace.weight * f (w.val.arFrob ℚ) := by
  rw [frobLaw,integral_smul_measure,integral_finsetSum_measure,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have wt : w.val.toPlace.weight = (Nat.card (AbovePrime K p) : ℝ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← FinPlace.sum_weight_abovePrime K p]
    exact Finset.sum_congr rfl fun u _ => FinPlace.weight_eq_of_p_eq (w.2.trans u.2.symm)
  · simp [wt]
  · exact fun _ _ => Integrable.of_finite

-- Same proof as (private) frobProb in ../Horizon
lemma prob_frobLaw (p : Nat.Primes) : IsProbabilityMeasure (frobLaw K p) := by
  have : Nonempty (AbovePrime K p) := by
    by_contra! hem
    simpa using FinPlace.sum_weight_abovePrime K p
  constructor
  rw [frobLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Nat.card_eq_fintype_card]
  simp
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

local notation "rt" => primeTerm (ramPrimes K) (frobLaw K)

lemma primeTerm_unram {p : Nat.Primes} (hp : p ∉ ramPrimes K) (k : ℕ+) :
    rt a.signal b.signal (p,k) = ∑ w : AbovePrime K p,
      w.val.toPlace.weight * overRow w.val a b k.val := by
  rw [primeTerm, Set.indicator_of_mem hp, integral_frobLaw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [overRow_unram _ _ _ ((notMem_ramPrimes K p).mp hp _ w.2)]
  conv_rhs => arg 2; rw [w.2]
  exact mul_left_comm ..

def symRow (q : Nat.Primes × ℕ+) :=
  rt a.signal b.signal q + rt b.signal a.signal q

lemma symRow_unram {p : Nat.Primes} (hp : p ∉ ramPrimes K) :
    HasSum (fun k => symRow a b (p,k)) (∑ w : AbovePrime K p, w.val.toPlace.weight * overlap w.val a b) := by
  simp only [symRow,primeTerm_unram _ _ hp, ← Finset.sum_add_distrib, ← mul_add]
  refine hasSum_sum fun w _ => HasSum.mul_left _ ?_
  have e := hasSum_pitches (hasSum_overRow w.val a b)
  have hz : overRow w.val a b 0 = 0 := by
    simp [overRow_corr,coeff_zero_unram _ ((notMem_ramPrimes K p).mp hp _ w.2)]
  simpa only [hz, sub_zero, overRow_neg] using e


lemma finite_symRow : (support (symRow a b)).Finite :=
  ((finite_support_primeTerm (ramPrimes K) (frobLaw K) a.signal.isSignal b.signal.isSignal).union
   (finite_support_primeTerm (ramPrimes K) (frobLaw K) b.signal.isSignal a.signal.isSignal)).subset
    (support_add ..)

lemma exists_symRow_sum :
    ∃ s : Finset (FinPlace K), (∀ v ∈ s, v.ramIdx ℚ = 1) ∧
      ∑' q, symRow a b q = ∑ v ∈ s, v.toPlace.weight * overlap v a b := by
  classical
  let t := ((finite_symRow a b).image Prod.fst).toFinset
  have hp (p) (hp : p ∈ t) : p ∉ ramPrimes K := by
    obtain ⟨⟨_,k⟩,hne,rfl⟩ := (Set.Finite.mem_toFinset _).mp hp
    intro hm
    exact hne (by simp [symRow,primeTerm,hm])
  refine ⟨t.biUnion (FinPlace.placesOver K), ?_, ?_⟩
  · intro v hv
    obtain ⟨p,hp',hv⟩ := Finset.mem_biUnion.mp hv
    exact (notMem_ramPrimes K p).mp (hp _ hp') v (by simpa using hv)
  rw [(summable_of_hasFiniteSupport (finite_symRow a b)).tsum_prod, tsum_eq_sum (s := t),
    Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p hp' => ?_
    rw [(symRow_unram a b (hp _ hp')).tsum_eq]
    symm
    exact Finset.sum_subtype _ (by simp) _
  · intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    simp only [FinPlace.mem_placesOver]
    exact fun _ e f => ne (e.symm.trans f)
  · intro p hm
    refine Eq.trans (tsum_congr (g := fun _ => 0) ?_) tsum_zero
    exact fun k => not_ne_iff.mp fun ne =>
      hm ((Set.Finite.mem_toFinset _).mpr ⟨_,ne,rfl⟩)

omit [IsGalois ℚ K] in
lemma pole_moment : poleMoment a.signal (1/2) = a.moment := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [Profile.signal_apply, mul_right_comm, ← exp_add]
  ring_nf

omit [IsGalois ℚ K] in
lemma pole_mass : poleMoment a.signal (-1/2) = a.mass := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [Profile.signal_apply,mul_right_comm, ← exp_add]
  ring_nf
  simp

theorem rawCross_overlap :
    ∃ s : Finset (FinPlace K), (∀ v ∈ s, v.ramIdx ℚ = 1) ∧
      rawCross (ramPrimes K) (frobLaw K) a.signal b.signal =
        a.mass * b.moment + b.mass * a.moment - ∑ v ∈ s, v.toPlace.weight * overlap v a b := by
  have := prob_frobLaw (K := K)
  obtain ⟨s,hs,e⟩ := exists_symRow_sum a b
  refine ⟨s,hs,?_⟩
  have ha := a.signal.isSignal
  have hb := b.signal.isSignal
  rw [← e, rawCross,rawForward_eq _ _ ha hb,rawForward_eq _ _ hb ha,
    pole_mass,pole_mass,pole_moment,pole_moment,sub_add_sub_comm,
    ← (summable_primeTerm _ _ ha hb).tsum_add (summable_primeTerm _ _ hb ha)]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
