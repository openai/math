module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action

/-!
# First-power asymptotic over places

Write rational-prime terms as sums over places with local degree weights.
The places with nontrivial inertia can be ignored asymptotically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Filter Set
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma place_above {p : Nat.Primes} (v : AbovePrime K p) : v.val.p = p := by
  rw [← v.val.p_below ℚ, v.prop]
  rfl

def degWeight (v : FPlace K) : ℝ := v.localDegree / (Module.finrank ℚ K : ℝ)

lemma degWeight_pos (v : FPlace K) : 0 < degWeight v := by
  have := v.localDegree_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  unfold degWeight
  positivity

variable (K) in
lemma finite_places_above {S : Set Nat.Primes} (hS : S.Finite) :
    {v : FPlace K | v.p ∈ S}.Finite := by
  apply (hS.biUnion fun p _ ↦ finite_range fun v : AbovePrime K p ↦ v.val).subset
  intro v hv
  exact mem_biUnion hv (mem_range.mpr ⟨⟨v, v.below_rat⟩, rfl⟩)

variable (K) in
lemma Cheb.finite_place_log_le (b : ℝ) : {v : FPlace K | Real.log v.p ≤ b}.Finite :=
  finite_places_above K (finite_log_prime_le b)

lemma tsum_places {f : FPlace K → ℝ} (hf : Summable f) :
    (∑' v, f v) = ∑' p : Nat.Primes, ∑ v : AbovePrime K p, f v := by
  let e : (Σ p, AbovePrime K p) ≃ FPlace K := Equiv.ofBijective (fun v ↦ v.2.val) (by
    constructor
    · rintro ⟨p,v⟩ ⟨q,w⟩ h
      change v.val = w.val at h
      have : p = q := by rw [← place_above v, ← place_above w, h]
      subst q
      rw [Subtype.ext h]
    · intro v
      exact ⟨⟨v.p, v, v.below_rat⟩, rfl⟩)
  rw [← e.tsum_eq f]
  refine (e.summable_iff.mpr hf).tsum_sigma.trans ?_
  exact tsum_congr fun p ↦ tsum_fintype _

variable (K) in
lemma unram_places : ∀ᶠ v : FPlace K in cofinite, v.ramificationIdx ℚ = 1 := by
  let d := NumberField.discr K
  have hd : 0 < d.natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hs : {p : Nat.Primes | (p : ℕ) ≤ d.natAbs}.Finite :=
    (finite_Iic d.natAbs).preimage Subtype.val_injective.injOn
  filter_upwards [(finite_places_above K hs).compl_mem_cofinite] with v hv
  refine v.ramificationIdx_eq_one_of_not_dvd_discr fun h ↦ hv (Nat.le_of_dvd hd ?_)
  simpa using Int.natAbs_dvd_natAbs.mpr h

variable [IsGalois ℚ K]

lemma frobDist_unram (v : FPlace K) (h : v.ramificationIdx ℚ = 1) (j : ℤ) :
    v.frobDist ℚ j = Law.point (v.frobOver ℚ ^ j) := by
  classical
  have hv := Subgroup.card_eq_one.mp ((v.card_inertiaOver ℚ).trans h)
  ext g
  simp [FPlace.frobDist, hv, Law.coset_apply, Law.point_apply, inv_mul_eq_one, eq_comm (a := g)]

lemma split_unram (v : FPlace K) (h : v.ramificationIdx ℚ = 1)
    (he : v.frobOver ℚ = 1) : v.localDegree = 1 := by
  rw [v.localDegree_eq, h, one_mul]
  have hm := v.frob_mem_frobCoset ℚ 1
  rw [he, zpow_one, v.one_mem_frobCoset ℚ] at hm
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hm)

lemma degWeight_above {p : Nat.Primes} (v : AbovePrime K p) :
    degWeight v.val = (Nat.card (AbovePrime K p) : ℝ)⁻¹ := by
  have h (w : AbovePrime K p) : w.val.relDegree ℚ = v.val.localDegree := by
    obtain ⟨σ,e⟩ := FPlace.exists_smul_eq (v.prop.trans w.prop.symm)
    rw [← e, FPlace.relDegree_smul, FPlace.relDegree_rat]
  rw [degWeight, ← (ratPlace p).sum_relDegree K,
    Finset.sum_congr rfl (fun w _ ↦ h w), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.cast_mul, ← div_div, Nat.card_eq_fintype_card]
  have hv : 0 < (v.val.localDegree : ℝ) := by exact_mod_cast v.val.localDegree_pos
  field_simp

lemma frobLaw_places (p : Nat.Primes) (j : ℤ) (F : Gal(K/ℚ) → ℝ) :
    (frobLaw K p j).expect F = ∑ v : AbovePrime K p,
      degWeight v.val * (v.val.frobDist ℚ j).expect F := by
  simp only [degWeight_above, expect_frobLaw, smul_eq_mul, Finset.mul_sum]

variable {f h : Gal(K/ℚ) → ℝ → ℝ}

namespace Cheb

/-- Summand for the place version of the asymptotic (not yet scaled). -/
def term (f h : Gal(K/ℚ) → ℝ → ℝ) (t : ℝ) (v : FPlace K)
    (L : Law Gal(K/ℚ)) : ℝ :=
  primeWeight (v.p, 1) * (degWeight v * corr L f h (Real.log v.p - t))

omit [IsGalois ℚ K] in
lemma summable_term (hf : BVTest f) (hh : BVTest h) (t : ℝ)
    (L : FPlace K → Law Gal(K/ℚ)) : Summable (fun v ↦ term f h t v (L v)) := by
  obtain ⟨R,hR⟩ := hf.corr_eq_zero_outside hh
  apply summable_of_hasFiniteSupport
  apply (finite_place_log_le K (R + t)).subset
  intro v hv
  change Real.log v.p ≤ R + t
  refine le_of_not_gt fun he ↦ hv ?_
  change term f h t v (L v) = 0
  rw [term, hR, mul_zero, mul_zero]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

lemma pSum_term (hf : BVTest f) (hh : BVTest h) (t : ℝ) :
    pSum K (firstPrimes univ) f (fun g x ↦ h g (x - t)) =
      ∑' v : FPlace K, term f h t v (v.frobDist ℚ 1) := by
  let e : Nat.Primes ≃ firstPrimes univ :=
    ⟨fun p ↦ ⟨(p,1), rfl, trivial⟩, fun j ↦ j.val.1, fun _ ↦ rfl,
      fun j ↦ Subtype.ext (Prod.ext rfl j.prop.1.symm)⟩
  rw [pSum, ← e.tsum_eq, tsum_places (summable_term hf hh t (fun v ↦ v.frobDist ℚ 1))]
  refine tsum_congr fun p ↦ ?_
  change pCorr K (p,1) _ _ = _
  rw [pCorr, corr_shift_right, corr, frobLaw_places, Finset.mul_sum]
  simp [term, corr, place_above, primeTime]

lemma tendsto_place (hf : BVTest f) (hh : BVTest h) {S : Set (FPlace K)} (hS : S ∈ cofinite) :
    Tendsto (fun t ↦ Real.exp (-t/2) *
      ∑' v, S.indicator (fun u ↦ term f h t u (Law.point (u.frobOver ℚ))) v)
      atTop (𝓝 (mass f (-1/2) * mass h (1/2))) := by
  let T := {v : FPlace K | v.ramificationIdx ℚ = 1} ∩ S
  have hT : Tᶜ.Finite := (show T ∈ cofinite from inter_mem (unram_places K) hS)
  obtain ⟨R,hR⟩ := hf.corr_eq_zero_outside hh
  have ev : ∀ᶠ t in atTop, ∀ v ∈ Tᶜ, Real.log v.p + R < t :=
    hT.eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
  apply (hf.tendsto_firstPrimes hh univ_mem).congr'
  filter_upwards [ev] with t ht
  rw [pSum_term hf hh]
  congr 1
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ T
  · rw [indicator_of_mem hv.2, frobDist_unram v hv.1, zpow_one]
  · have hz (L) : term f h t v L = 0 := by
      rw [term, hR, mul_zero, mul_zero]
      exact lt_of_lt_of_le (by linarith [ht v hv]) (neg_le_abs _)
    simp [Set.indicator, hz]

/-! ## Use two boxes

Compute correlation of interval tests. Gives the prime asymptotic
with an extra small averaging window.
-/

open MeasureTheory

section
variable {G : Type}

open Classical in
def box (g : G) (c a b : ℝ) (k : G) : ℝ → ℝ :=
  if k = g then (Ioo a b).indicator (fun x ↦ Real.exp (c*x)) else 0

lemma box_BV (g : G) (c a b : ℝ) : BVTest (box g c a b) := by
  classical
  let f (k : G) := (Ioo a b).indicator (fun _ ↦ if k = g then (1:ℝ) else 0)
  have hf : BVTest f :=
    ⟨fun _ ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (support_indicator_subset.trans Ioo_subset_Icc_self),
      fun _ ↦ .indicator_const inferInstance _⟩
  convert! hf.exp_mul c using 1
  ext k x
  simp only [box, f, apply_ite (fun f : ℝ → ℝ ↦ f x), indicator]
  split_ifs <;> simp

lemma mass_box [Finite G] {a b : ℝ} (hab : a ≤ b) (g : G) (c s : ℝ) :
    mass (box g c a b) s =
      (Nat.card G : ℝ)⁻¹ * ∫ x in a..b, Real.exp ((s+c) * x) := by
  let := Fintype.ofFinite G
  rw [mass_def, Finset.sum_eq_single g, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [box, indicator, ↓reduceIte]
    split_ifs <;> simp [← Real.exp_add, add_mul]
  · intro k _ h
    simp [box, h]
  · simp

/-- Smoothing on the first slot. -/
def tent (d l r a b y : ℝ) :=
  ∫ x in Ioo l r, (Ioo a b).indicator (fun z ↦ Real.exp (d * (z-y))) (x+y)

open Classical in
lemma corr_box [Group G] [Finite G] (g k : G) (d l r a b y : ℝ) :
    corr (Law.point k) (box 1 (1/2) l r) (box g (d-1/2) a b) y =
      if k = g then
        (Nat.card G : ℝ)⁻¹ * (Real.exp ((d-1/2)*y) * tent d l r a b y)
      else 0 := by
  let := Fintype.ofFinite G
  rw [corr_def, Law.expect_point, Finset.sum_eq_single (1 : G), mul_one]
  · by_cases h : k = g
    · subst k
      rw [_root_.ite_eq_left rfl, tent, ← integral_indicator measurableSet_Ioo]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [box, ↓reduceIte, indicator]
      split_ifs <;> try simp only [mul_zero, zero_mul]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · simp [box, h]
  · intro k' _ h
    simp [box, h]
  · simp

end

/-- Positive functional summands. -/
def toll (S : Set (FPlace K)) (g : Gal(K/ℚ)) (d t : ℝ) (v : FPlace K) : ℝ :=
  {u ∈ S | u.frobOver ℚ = g}.indicator
    (fun u ↦ degWeight u * Real.log u.p * Real.exp (-Real.log u.p + d * (Real.log u.p - t))) v

lemma toll_nonneg (S : Set (FPlace K)) (g : Gal(K/ℚ)) (d t : ℝ) (v : FPlace K) :
    0 ≤ toll S g d t v :=
  indicator_nonneg (fun u _ ↦ mul_nonneg
    (mul_pos (degWeight_pos u) (log_prime_pos _)).le (Real.exp_pos _).le) _

def run (S : Set (FPlace K)) (g : Gal(K/ℚ)) (d : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' v, toll S g d t v * F (Real.log v.p - t)

def smooth (d l r a b y : ℝ) := tent d l r a b y / (r - l)

lemma tendsto_smooth {S : Set (FPlace K)} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) (d : ℝ) {l r a b : ℝ} (hl : l < r) (hab : a ≤ b) :
    Tendsto (run S g d (smooth d l r a b))
      atTop (𝓝 ((∫ x in a..b, Real.exp (d*x)) / Module.finrank ℚ K)) := by
  classical
  have hcard := IsGalois.card_aut_eq_finrank ℚ K
  have hc : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hp := sub_pos.mpr hl
  have H := (tendsto_place (box_BV 1 (1/2) l r) (box_BV g (d-1/2) a b) hS).const_mul
    ((Module.finrank ℚ K : ℝ) / (r-l))
  rw [mass_box hl.le, mass_box hab, hcard,
    show (-1/2 : ℝ) + 1/2 = 0 by ring, show 1/2 + (d-1/2) = d by ring] at H
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one] at H
  have he (I : ℝ) : (Module.finrank ℚ K : ℝ) / (r-l) *
      ((Module.finrank ℚ K : ℝ)⁻¹ * (r-l) * ((Module.finrank ℚ K : ℝ)⁻¹ * I)) =
      I / (Module.finrank ℚ K : ℝ) := by field_simp
  rw [he] at H
  refine H.congr fun t ↦ ?_
  rw [← tsum_mul_left, ← tsum_mul_left, run]
  refine tsum_congr fun v ↦ ?_
  simp only [toll, term, indicator, corr_box, hcard, _root_.Set.mem_ofPred]
  by_cases hv : v ∈ S
  · by_cases hg : v.frobOver ℚ = g
    · simp only [hv, hg, and_self, ↓reduceIte, primeWeight, primeTime, smooth]
      norm_num
      rw [show -Real.log v.p + d * (Real.log v.p - t) =
        -t/2 + (-Real.log v.p / 2) + (d-1/2)*(Real.log v.p - t) by ring,
        Real.exp_add, Real.exp_add]
      field_simp
    · simp [hv, hg]
  · simp [hv]

end Cheb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
