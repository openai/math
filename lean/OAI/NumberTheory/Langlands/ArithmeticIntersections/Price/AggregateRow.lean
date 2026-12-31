module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAggregate
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeRows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam

/-!
# Rows for aggregation

Basic facts on the pitch rows, especially removing conjugation averaging
by permutation of places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Filter Function Real
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K) (a : Gal(K/ℚ) → ℝ → ℂ)

local notation "G" => Gal(K/ℚ)

lemma coeff_contact (g : G) : coeff v 0 1 g = v.contact g := by
  rw [coeff]
  by_cases hg : g ∈ v.inertia ℚ
  · simp [hg, v.contact_eq]
  · simp [hg,v.contact_eq_zero hg]

private lemma pow_frob (σ : G) (i : ℤ) :
    (σ • v).IsFrobPow (MulAut.conj σ (v.arFrob ℚ ^ i)) i := by
  have e : (σ • v).IsFrobPow (MulAut.conj σ (v.arFrob ℚ)) 1 := by
    rw [FinPlace.isFrobPow_iff, zpow_neg,zpow_one]
    apply IsArithFrobAt.mul_inv_mem_inertia _ ((σ • v).isArithFrobAt ℚ)
    rw [FinPlace.asIdeal_smul]
    exact IsArithFrobAt.conj (v.isArithFrobAt ℚ) _
  induction i using Int.induction_on
  · simp [FinPlace.isFrobPow_zero]
  · rename_i ih
    rw [zpow_add,zpow_one,map_mul]
    exact ih.mul e
  · rename_i ih
    rw [sub_eq_add_neg,zpow_add,zpow_neg _ 1,zpow_one,map_mul,map_inv]
    exact ih.mul e.inv

omit [IsGalois ℚ K] in
lemma inertia_conjugate (σ g : G) :
    MulAut.conj σ g ∈ (σ • v).inertia ℚ ↔ g ∈ v.inertia ℚ := by
  have t : 0 < (σ • v).contact (MulAut.conj σ g) ↔ 0 < v.contact g := by rw [MulAut.conj_apply,v.contact_smul]
  rw [FinPlace.contact_pos, FinPlace.contact_pos] at t
  by_cases h : g = 1
  · simp [h]
  have h' : MulAut.conj σ g ≠ 1 := by simpa using h
  simpa only [and_iff_left h,and_iff_left h'] using t

private lemma frobPow_conjugate (σ g : G) (i : ℤ) :
    (σ • v).IsFrobPow (MulAut.conj σ g) i ↔ v.IsFrobPow g i := by
  rw [FinPlace.IsFrobPow, ← pow_frob v σ i,FinPlace.row_eq, ← map_inv, ← map_mul,
    inertia_conjugate, FinPlace.IsFrobPow,FinPlace.row_eq]

omit [IsGalois ℚ K] in
lemma smul_p (σ : G) : (σ • v).p = v.p := by
  rw [FinPlace.smul_def, FinPlace.p_restrict]


lemma coeff_conjugate (σ g : G) (i : ℤ) :
    coeff (σ • v) i 1 (MulAut.conj σ g) = coeff v i 1 g := by
  by_cases hi : i = 0
  · rw [hi, coeff_contact, coeff_contact, MulAut.conj_apply,v.contact_smul]
  · classical
    simp only [coeff, ite_eq_right hi,matched_iff_frobPow, inv_one,one_mul,
      frobPow_conjugate, FinPlace.ramIdx_smul,smul_p]

lemma aggRow_conjugate (σ : G) (i : ℤ) :
    aggRow v (fun g => a (MulAut.conj σ g)) i = aggRow (σ • v) a i := by
  exact Fintype.sum_equiv (MulAut.conj σ).toEquiv _ _ fun g => by
    rw [← coeff_conjugate v σ g i,smul_p]
    rfl

lemma aggRow_zero :
    aggRow v a 0 = ∑ g, v.contact g * (a g 0).re := by
  simp [aggRow,coeff_contact]

lemma aggRow_neg (hh : ∀ g x, a (g⁻¹) (-x) = conj (a g x)) (i : ℤ) :
    aggRow v a (-i) = aggRow v a i := by
  symm
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply,Int.cast_neg,neg_mul,hh,Complex.conj_re]
  rw [coeff_swap]

  have e := coeff_mul_left v (-i) 1 1 g
  rw [mul_one,mul_one] at e
  rw [e,mul_comm (exp _) (coeff ..),mul_assoc (coeff ..), ← exp_add]
  ring_nf

variable {a}

private lemma row_zero (B : ℝ) (h : ∀ g x, a g x ≠ 0 → |x| ≤ B)
    (j : ℤ) (hne : aggRow v a j ≠ 0) :
    |(j : ℝ)| * logPrime v.p ≤ B := by
  by_contra! hj
  apply hne
  refine Finset.sum_eq_zero fun g _ => ?_
  have e : a g (j * logPrime v.p) = 0 := by
    by_contra ne
    have := h _ _ ne
    rw [abs_mul,abs_of_pos (logPrime_pos _)] at this
    exact hj.not_ge this
  simp [e]

lemma finite_aggRow (ha : ∀ g, HasCompactSupport (a g)) :
    {vj : FinPlace K × ℤ | aggRow vj.1 a vj.2 ≠ 0}.Finite := by
  obtain ⟨B,hB⟩ := ((isCompact_iUnion ha).image continuous_abs).bddAbove
  have h (g : Gal(K/ℚ)) x (hx : a g x ≠ 0) : |x| ≤ B :=
    hB ⟨x,Set.mem_iUnion.mpr ⟨g,subset_closure hx⟩,rfl⟩
  have s := eventually_cofinite.mp (FinPlace.eventually_ramIdx ℚ K)
  have t := ((finite_primeTime_le B).image Prod.fst).biUnion
    (fun p _ => (FinPlace.placesOver K p).finite_toSet)
  obtain ⟨n,hn⟩ := exists_int_gt (B / log 2)
  refine ((s.union t).prod (Set.finite_Icc (-n) n)).subset ?_
  rintro ⟨v,j⟩ (hne : aggRow v a j ≠ 0)
  have he := row_zero v B h j hne
  constructor
  · by_cases hj : j = 0
    · left
      intro hram
      exact hne (by simp [hj,aggRow,coeff_zero_unram v hram])
    · right
      refine Set.mem_biUnion ⟨(v.p,1),?_,rfl⟩ (by simp)
      rw [Set.mem_ofPred_eq,primeTime_one]
      exact (le_mul_of_one_le_left (logPrime_pos _).le (by exact_mod_cast (show 1 ≤ |j| by have := abs_pos.mpr hj; omega))).trans he
  · have hn' : |(j:ℝ)| ≤ B / log 2 :=
      (le_div_iff₀ (log_pos (by norm_num))).mpr
        ((mul_le_mul_of_nonneg_left (log_two_le_logPrime _) (abs_nonneg _)).trans he)
    exact abs_le.mp (by exact_mod_cast hn'.trans hn.le)

lemma summable_rows (ha : ∀ g, HasCompactSupport (a g)) :
    Summable (aggRow v a) :=
  summable_of_hasFiniteSupport ((finite_aggRow ha).preimage (Set.injOn_of_injective
    (show Injective (Prod.mk v) from fun _ _ e => (Prod.mk.inj e).2)))

/-- Place-weighted sum. -/
def overAll (a : G → ℝ → ℂ) :=
  ∑' v : FinPlace K, v.toPlace.weight * ∑' j, aggRow v a j

lemma overAll_conjugate (σ : G) :
    overAll (fun g => a (MulAut.conj σ g)) = overAll a := by
  unfold overAll
  refine (tsum_congr ?_).trans ((MulAction.toPerm σ).tsum_eq _)
  intro v
  change _ = (σ • v).toPlace.weight * _
  rw [FinPlace.weight_eq_of_p_eq (smul_p v σ)]
  exact congrArg _ (tsum_congr (aggRow_conjugate v a σ))

lemma summable_weight_rowSum (ha : ∀ g, HasCompactSupport (a g)) :
    Summable (fun v : FinPlace K => v.toPlace.weight * ∑' j, aggRow v a j) := by
  apply summable_of_hasFiniteSupport
  refine ((finite_aggRow ha).image Prod.fst).subset fun v hv => ?_
  by_contra ne
  have e (j) : aggRow v a j = 0 := not_ne_iff.mp fun h => ne ⟨(v,j),h,rfl⟩
  exact hv (by simp [e])

lemma overAll_linear {ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ι → G → ℝ → ℂ)
    (hb : ∀ i g, HasCompactSupport (b i g))
    (e : ∀ g x, (a g x).re = ∑ i, w i * (b i g x).re) :
    overAll a = ∑ i, w i * overAll (b i) := by
  have er (v : FinPlace K) (j) : aggRow v a j = ∑ i, w i * aggRow v (b i) j := by
    simp only [aggRow,e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => mul_left_comm ..
  unfold overAll
  simp_rw [← tsum_mul_left (a := w _)]
  rw [← Summable.tsum_finsetSum (fun i _ => (summable_weight_rowSum (hb i)).mul_left (w i))]
  refine tsum_congr fun v => ?_
  simp_rw [er]
  rw [Summable.tsum_finsetSum (fun i _ => (summable_rows v (hb i)).mul_left (w i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tsum_mul_left,mul_left_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
