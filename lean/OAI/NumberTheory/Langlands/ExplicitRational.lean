module

public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.NumberTheory.Langlands.LFuncPrimes

/-!
# Regrouping by rational prime powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable {K : Type} [Field K] [NumberField K]
  (r : FinPlace K × ℕ+) (m : Nat.Primes × ℕ+)

/-- Rational prime power (the norm). -/
def primeBelow : Nat.Primes × ℕ+ :=
  (r.1.p, ⟨r.1.resDeg * r.2, Nat.mul_pos r.1.resDeg_pos r.2.pos⟩)

lemma FinPlace.logNorm_eq (v : FinPlace K) :
    v.logNorm = v.resDeg * logPrime v.p := by
  rw [logNorm, v.q_eq, logPrime, Nat.cast_pow, Real.log_pow]

lemma primeTime_primeBelow : primeTime (primeBelow r) = primeTimeK r := by
  rw [primeTime, primeTimeK, r.1.logNorm_eq]
  change (↑(r.1.resDeg * r.2) : ℝ) * logPrime r.1.p = _
  push_cast
  ring

lemma primeWeightK_eq :
    primeWeightK r = r.1.resDeg * primeWeight (primeBelow r) := by
  rw [primeWeightK, primeWeight, primeTime_primeBelow, r.1.logNorm_eq, mul_assoc]
  rfl

variable (K)

lemma finite_primeBelow : Set.Finite {r : FinPlace K × ℕ+ | primeBelow r = m} :=
  (finite_fiber_primeNormK K (m.1.val ^ (m.2 : ℕ))).subset (by
    rintro r (h : primeBelow r = m)
    rw [← h]
    exact primeNormK_pow r)

/-- Finite fiber of the norm for prime powers. -/
def powersOver : Finset (FinPlace K × ℕ+) :=
  (finite_primeBelow K m).toFinset

variable {K}

@[simp] lemma mem_powersOver : r ∈ powersOver K m ↔ primeBelow r = m := by
  simp [powersOver]

variable (K) in
lemma fst_injOn_powersOver : InjOn Prod.fst (powersOver K m : Set (FinPlace K × ℕ+)) := by
  intro r hr s hs e
  have h := ((mem_powersOver ..).mp hr).trans ((mem_powersOver ..).mp hs).symm
  have hd : r.1.resDeg * r.2 = (s.1.resDeg * s.2 : ℕ) :=
    congrArg (fun x ↦ x.2.val) h
  rw [e] at hd
  exact Prod.ext e (Subtype.ext (Nat.eq_of_mul_eq_mul_left s.1.resDeg_pos hd))

variable (K) in
lemma sum_resDeg_powersOver_le :
    ∑ r ∈ powersOver K m, r.1.resDeg ≤ Module.finrank ℚ K := by
  classical
  refine le_trans ?_ (FinPlace.sum_resDeg_le K m.1)
  have hi : (powersOver K m).image Prod.fst ⊆ FinPlace.placesOver K m.1 := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    rw [FinPlace.mem_placesOver, ← (mem_powersOver ..).mp hr]
    rfl
  simpa only [Finset.sum_image (fst_injOn_powersOver K m)] using
    (Finset.sum_le_sum_of_subset (f := FinPlace.resDeg) hi)

/-- Rational-prime coefficients associated to given coefficients at prime powers of K.
The residue degree converts the logarithmic weight. -/
def rationalCoeffs (b : FinPlace K × ℕ+ → ℂ) (m : Nat.Primes × ℕ+) : ℂ :=
  ∑ r ∈ powersOver K m, r.1.resDeg * b r

lemma norm_rationalCoeffs_le {b : FinPlace K × ℕ+ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ∈ powersOver K m, ‖b r‖ ≤ C) :
    ‖rationalCoeffs b m‖ ≤ Module.finrank ℚ K * C := by
  apply (norm_sum_le ..).trans
  have h : (∑ r ∈ powersOver K m, (r.1.resDeg : ℝ)) ≤ Module.finrank ℚ K := by
    exact_mod_cast sum_resDeg_powersOver_le K m
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hC)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [norm_mul, Complex.norm_natCast]
  gcongr
  exact hb r hr

lemma hasSum_powersOver {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {b : FinPlace K × ℕ+ → G} {a : G} (hb : HasSum b a) :
    HasSum (fun m ↦ ∑ r ∈ powersOver K m, b r) a := by
  have e (m) : primeBelow (K := K) ⁻¹' {m} = (powersOver K m : Set _) := by ext; simp
  have e2 (m) : ∑ r ∈ powersOver K m, b r =
      ∑' r : primeBelow (K := K) ⁻¹' {m}, b r := by
    rw [e]
    exact ((powersOver K m).tsum_subtype b).symm
  simp_rw [e2]
  exact hb.tsum_fiberwise primeBelow

lemma weight_rationalCoeffs (b : FinPlace K × ℕ+ → ℂ) :
    primeWeight m * rationalCoeffs b m =
      ∑ r ∈ powersOver K m, primeWeightK r * b r := by
  rw [rationalCoeffs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [primeWeightK_eq, (mem_powersOver ..).mp hr]
  push_cast
  ring

lemma hasSum_rationalCoeffs {b : FinPlace K × ℕ+ → ℂ} (h : ℝ → ℂ) {a : ℂ}
    (hb : HasSum (fun r ↦ primeWeightK r * b r * h (primeTimeK r)) a) :
    HasSum (fun m ↦ primeWeight m * rationalCoeffs b m * h (primeTime m)) a := by
  have e (m) : primeWeight m * rationalCoeffs b m * h (primeTime m) =
      ∑ r ∈ powersOver K m, primeWeightK r * b r * h (primeTimeK r) := by
    rw [weight_rationalCoeffs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← (mem_powersOver ..).mp hr, primeTime_primeBelow]
  simp_rw [e]
  exact hasSum_powersOver hb

lemma summable_weightK_mul {b : FinPlace K × ℕ+ → ℂ} {h : ℝ → ℂ}
    (hh : HasCompactSupport h) :
    Summable (fun r ↦ primeWeightK r * b r * h (primeTimeK r)) := by
  apply summable_of_hasFiniteSupport
  obtain ⟨a, ha⟩ := hh.bddAbove
  refine (mem_cofinite.mp ((tendsto_primeTimeK K).eventually (eventually_gt_atTop a))).subset ?_
  intro r hr hr'
  refine not_lt_of_ge (show primeTimeK r ≤ a from ha ?_) hr'
  apply subset_tsupport
  intro e
  exact hr (by simp only [e, mul_zero])

end OAI.NumberTheory.Langlands
