module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import Mathlib.Analysis.PSeries

/-!
# Prime term in the explicit formula

Its series has finite support on compactly supported tests. When restricted to
finitely many primes, or to powers at least three, even the series of its scalar
weights converges absolutely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common Set Filter MeasureTheory

abbrev PrimeIndex := Nat.Primes × ℕ+

def primeTime (j : PrimeIndex) : ℝ := j.2 * Real.log j.1

def primeWeight (j : PrimeIndex) : ℝ :=
  Real.log j.1 * Real.exp (-primeTime j / 2)

private lemma p_ge (p : Nat.Primes) : 2 ≤ (p : ℝ) := by
  exact_mod_cast p.2.two_le

lemma log_two_le_log_prime (p : Nat.Primes) : Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (p_ge p)

lemma log_prime_pos (p : Nat.Primes) : 0 < Real.log p :=
  lt_of_lt_of_le (Real.log_pos (by norm_num : (1:ℝ) < 2)) (log_two_le_log_prime p)

lemma log_le_primeTime (j : PrimeIndex) : Real.log j.1 ≤ primeTime j :=
  le_mul_of_one_le_left (log_prime_pos _).le (by exact_mod_cast (Nat.succ_le_of_lt j.2.pos))

lemma log_two_le_primeTime (j : PrimeIndex) : Real.log 2 ≤ primeTime j :=
  (log_two_le_log_prime _).trans (log_le_primeTime j)

lemma primeTime_pos (j : PrimeIndex) : 0 < primeTime j :=
  (log_prime_pos _).trans_le (log_le_primeTime j)

lemma primeWeight_pos (j : PrimeIndex) : 0 < primeWeight j :=
  mul_pos (log_prime_pos _) (Real.exp_pos _)

lemma finite_log_prime_le (R : ℝ) : {p : Nat.Primes | Real.log p ≤ R}.Finite := by
  apply ((finite_Iic ⌊Real.exp R⌋₊).preimage Subtype.val_injective.injOn).subset
  intro p h
  exact Nat.le_floor ((Real.log_le_iff_le_exp (by linarith [p_ge p] : 0 < (p : ℝ))).mp h)

lemma finite_primeTime_le (R : ℝ) : {j | primeTime j ≤ R}.Finite := by
  have hk := (finite_Iic ⌊R / Real.log 2⌋₊).preimage
    (Subtype.val_injective (p := fun k : ℕ ↦ 0 < k)).injOn
  apply ((finite_log_prime_le R).prod hk).subset
  intro j h
  refine ⟨(log_le_primeTime j).trans h, Nat.le_floor ?_⟩
  refine (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_left (log_two_le_log_prime _) (by positivity)

lemma summable_primeWeight {S : Set PrimeIndex}
    (h : ∀ᶠ j in cofinite, j ∈ S → 3 ≤ (j.2 : ℕ)) : Summable (fun j : S ↦ primeWeight j) := by
  let a := fun p : Nat.Primes ↦ Real.exp (Real.log p * (-5 / 4))
  let b := fun k : ℕ+ ↦ Real.exp ((k : ℝ) * (-Real.log 2 / 24))
  have ha : Summable a := by
    have h' : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-5 / 4 : ℝ)) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Subtype.val_injective
    exact h'.congr (fun p ↦ Real.rpow_def_of_pos (by linarith [p_ge p]) _)
  have hb : Summable b := by
    have e : Real.exp (-Real.log 2 / 24) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
    have h' : Summable (fun k : ℕ+ ↦ Real.exp (-Real.log 2 / 24) ^ (k : ℕ)) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le e).comp_injective Subtype.val_injective
    exact h'.congr (fun k ↦ (Real.exp_nat_mul ..).symm)
  have hab := ha.mul_of_nonneg hb (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  apply ((hab.mul_left 8).subtype S).of_norm_bounded_eventually
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with j hj
  have hj' : (3 : ℝ) ≤ (j.val.2 : ℝ) := by exact_mod_cast hj j.prop
  rw [Real.norm_eq_abs, abs_of_pos (primeWeight_pos _)]
  have hlog : Real.log j.val.1 ≤ 8 * Real.exp (Real.log j.val.1 / 8) := by
    linarith [Real.add_one_le_exp (Real.log j.val.1 / 8)]
  apply le_trans (mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le)
  change _ ≤ 8 * (a j.val.1 * b j.val.2)
  simp only [mul_assoc, ← Real.exp_add, a, b, primeTime]
  gcongr 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (log_prime_pos j.val.1).le,
    mul_le_mul_of_nonneg_left (log_two_le_log_prime j.val.1)
      (by positivity : 0 ≤ (j.val.2 : ℝ))]

lemma summable_primeWeight_of_finite {S : Set PrimeIndex} {p : Set Nat.Primes} (hp : p.Finite)
    (h : ∀ j ∈ S, (j.2 : ℕ) < 3 → j.1 ∈ p) : Summable (fun j : S ↦ primeWeight j) := by
  apply summable_primeWeight
  have hk := (finite_Iio (3 : ℕ)).preimage
    (Subtype.val_injective (p := fun k : ℕ ↦ 0 < k)).injOn
  filter_upwards [(hp.prod hk).compl_mem_cofinite] with j hj
  exact fun hjS ↦ le_of_not_gt fun hlt ↦ hj ⟨h j hjS hlt, hlt⟩

/-! ## Prime term -/

variable (K : Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K]

def pCorr (j : PrimeIndex) (f h : Gal(K/ℚ) → ℝ → ℝ) : ℝ :=
  primeWeight j * corr (frobLaw K j.1 j.2) f h (primeTime j)

def pTerm (f : Gal(K/ℚ) → ℝ → ℝ) : ℝ :=
  ∑' j, pCorr K j f f

def pSum (S : Set PrimeIndex) (f h : Gal(K/ℚ) → ℝ → ℝ) : ℝ :=
  ∑' j : S, pCorr K j f h

variable {K} {f h k : Gal(K/ℚ) → ℝ → ℝ}

lemma pCorr_nonneg (hf : 0 ≤ f) (hh : 0 ≤ h) (j : PrimeIndex) : 0 ≤ pCorr K j f h :=
  mul_nonneg (primeWeight_pos j).le (corr_nonneg _ hf hh _)

lemma pTerm_nonneg (hf : 0 ≤ f) : 0 ≤ pTerm K f :=
  tsum_nonneg fun j ↦ pCorr_nonneg hf hf j

lemma pSum_nonneg (hf : 0 ≤ f) (hh : 0 ≤ h) (S : Set PrimeIndex) : 0 ≤ pSum K S f h :=
  tsum_nonneg fun _ ↦ pCorr_nonneg hf hh _

lemma pCorr_zero {j : PrimeIndex}
    (he : ∀ g g' x, f g x ≠ 0 → h g' (x + primeTime j) = 0) :
    pCorr K j f h = 0 := by
  rw [pCorr, corr_eq_zero _ he, mul_zero]

lemma pSum_zero {S : Set PrimeIndex}
    (he : ∀ j ∈ S, ∀ g g' x, f g x ≠ 0 → h g' (x + primeTime j) = 0) :
    pSum K S f h = 0 := by
  have hz (j : S) : pCorr K j f h = 0 := pCorr_zero (he _ j.prop)
  simp [pSum, hz]

lemma pSum_univ (f h : Gal(K/ℚ) → ℝ → ℝ) :
    pSum K univ f h = ∑' j, pCorr K j f h := by
  exact (Equiv.Set.univ PrimeIndex).tsum_eq (fun j ↦ pCorr K j f h)

namespace BVTest

lemma finite_pCorr_support (hf : BVTest f) (hh : BVTest h) :
    (Function.support (fun j ↦ pCorr K j f h)).Finite := by
  obtain ⟨R, hR⟩ := hf.corr_eq_zero_outside hh
  apply (finite_primeTime_le R).subset
  exact fun j hj ↦ le_of_not_gt fun ht ↦ hj (by
    change pCorr K j f h = 0
    rw [pCorr, hR _ _ (ht.trans_le (le_abs_self _)), mul_zero])

lemma summable_pCorr (hf : BVTest f) (hh : BVTest h) : Summable (fun j ↦ pCorr K j f h) :=
  summable_of_hasFiniteSupport (hf.finite_pCorr_support hh)

lemma hasSum_pTerm (hf : BVTest f) : HasSum (fun j ↦ pCorr K j f f) (pTerm K f) :=
  (hf.summable_pCorr hf).hasSum

lemma hasSum_pSum (hf : BVTest f) (hh : BVTest h) (S : Set PrimeIndex) :
    HasSum (fun j : S ↦ pCorr K j f h) (pSum K S f h) :=
  ((hf.summable_pCorr hh).subtype S).hasSum

lemma pSum_add_compl (hf : BVTest f) (hh : BVTest h) (S : Set PrimeIndex) :
    pSum K S f h + pSum K Sᶜ f h = ∑' j, pCorr K j f h :=
  ((hf.summable_pCorr hh).subtype S).tsum_add_tsum_compl
    ((hf.summable_pCorr hh).subtype Sᶜ)

lemma pSum_add_left (hf : BVTest f) (hh : BVTest h) (hk : BVTest k) (S : Set PrimeIndex) :
    pSum K S (f + h) k = pSum K S f k + pSum K S h k := by
  refine ((HasSum.congr_fun ((hf.hasSum_pSum hk S).add (hh.hasSum_pSum hk S)) ?_) :
    HasSum (fun j : S ↦ pCorr K j (f + h) k) _).tsum_eq
  simp only [pCorr, hf.corr_add_left hh hk, mul_add, implies_true]

lemma pSum_add_right (hf : BVTest f) (hh : BVTest h) (hk : BVTest k) (S : Set PrimeIndex) :
    pSum K S f (h + k) = pSum K S f h + pSum K S f k := by
  refine ((HasSum.congr_fun ((hf.hasSum_pSum hh S).add (hf.hasSum_pSum hk S)) ?_) :
    HasSum (fun j : S ↦ pCorr K j f (h + k)) _).tsum_eq
  simp only [pCorr, hf.corr_add_right hh hk, mul_add, implies_true]

lemma pSum_sum_left {ι : Type*} {s : Finset ι} {f : ι → Gal(K/ℚ) → ℝ → ℝ}
    (hf : ∀ i ∈ s, BVTest (f i)) (hh : BVTest h) (S : Set PrimeIndex) :
    pSum K S (∑ i ∈ s, f i) h = ∑ i ∈ s, pSum K S (f i) h := by
  have ha := hasSum_sum (fun i hi ↦ (hf i hi).hasSum_pSum hh S)
  refine ((ha.congr_fun ?_) :
    HasSum (fun j : S ↦ pCorr K j (∑ i ∈ s, f i) h) _).tsum_eq
  simp only [pCorr, corr_sum_left hf hh, Finset.mul_sum, implies_true]

lemma pSum_sum_right {ι : Type*} {s : Finset ι} {h : ι → Gal(K/ℚ) → ℝ → ℝ}
    (hf : BVTest f) (hh : ∀ i ∈ s, BVTest (h i)) (S : Set PrimeIndex) :
    pSum K S f (∑ i ∈ s, h i) = ∑ i ∈ s, pSum K S f (h i) := by
  have ha := hasSum_sum (fun i hi ↦ hf.hasSum_pSum (hh i hi) S)
  refine ((ha.congr_fun ?_) :
    HasSum (fun j : S ↦ pCorr K j f (∑ i ∈ s, h i)) _).tsum_eq
  simp only [pCorr, hf.corr_sum_right hh, Finset.mul_sum, implies_true]

lemma abs_pCorr_le (hf : BVTest f) (hh : BVTest h) (j : PrimeIndex) :
    |pCorr K j f h| ≤ primeWeight j * ((l2Sq f + l2Sq h) / 2) := by
  rw [pCorr, abs_mul, abs_of_pos (primeWeight_pos _)]
  gcongr
  · exact (primeWeight_pos _).le
  exact hf.abs_corr_le hh _ _

lemma abs_pSum_le (hf : BVTest f) (hh : BVTest h) {S : Set PrimeIndex}
    (hs : Summable (fun j : S ↦ primeWeight j)) :
    |pSum K S f h| ≤ (∑' j : S, primeWeight j) * ((l2Sq f + l2Sq h) / 2) := by
  have hs' := hs.hasSum.mul_right ((l2Sq f + l2Sq h) / 2)
  exact abs_le.mpr
    ⟨hasSum_le (fun j ↦ (abs_le.mp (hf.abs_pCorr_le hh _)).1) hs'.neg (hf.hasSum_pSum hh S),
     hasSum_le (fun j ↦ (abs_le.mp (hf.abs_pCorr_le hh _)).2) (hf.hasSum_pSum hh S) hs'⟩

lemma pTerm_le_pSum_add (hf : BVTest f) {S : Set PrimeIndex}
    (hs : Summable (fun j : ↥(Sᶜ) ↦ primeWeight j)) :
    pTerm K f ≤ pSum K S f f + (∑' j : ↥(Sᶜ), primeWeight j) * l2Sq f := by
  rw [pTerm, ← hf.pSum_add_compl hf S]
  gcongr
  simpa using (abs_le.mp (hf.abs_pSum_le hf hs)).2

end BVTest

/-! ## Shifting -/

section

variable {G : Type} [Group G] [Finite G]

lemma corr_shift_right (L : Law G) (f h : G → ℝ → ℝ) (t w : ℝ) :
    corr L f (fun g x ↦ h g (x - t)) w = corr L f h (w - t) := by
  simp only [corr, ← add_sub_assoc]

lemma corr_shift_left (L : Law G) (f h : G → ℝ → ℝ) (t w : ℝ) :
    corr L (fun g x ↦ f g (x - t)) h w = corr L f h (w + t) := by
  rw [corr_swap, corr_swap L, corr_shift_right]
  congr 1
  ring

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
