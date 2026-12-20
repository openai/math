module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.FractionField
public import OAI.Analysis.Nonarchimedean.Ultrametric.Basic
public import OAI.RingTheory.AdditiveSubstitution.Projection
public import OAI.RingTheory.AdditiveSubstitution.Reduction
public import OAI.RingTheory.Frobenius.Field
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.AlgebraicGeometry.Resolution.Arcs.PolynomialFactors

/-!
# Polynomial approximation from additive relations

A bounded series satisfying an approximate additive relation admits a
polynomial approximation after extending an integral additive substitution,
provided its rescalings have sparse reduction. The error is at most one.
This is `exists_polynomial_approximation_in_extension`.

First consider a normalized relation with polynomial coefficients of norm one.
If every polynomial approximation has error greater than one, a truncation at
degree `N` leaves a nonzero tail. After rescaling, only the highest Frobenius
power `q` contributes to the reduced relation. The resulting reduced tail
`v` satisfies `F v^q = H` with `deg H ≤ deg F + N q`. Its translation
difference is polynomial, so `v` must be polynomial. The degree bound then
contradicts the vanishing of its first `N+1` coefficients.

For a general relation, normalize at the infimum of the approximation errors.
The normalized relation gives an approximation at this scale, with a strict
improvement if the infimum exceeds one. Projection back through the substitution
gives the desired bound.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory OAI.RingTheory.Frobenius
open Filter OAI.Analysis.Nonarchimedean BoundedSeries
open scoped Topology

universe u

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-! ## Truncation and the degree of the reduced tail -/

section Truncation

/-- The coefficients of the bounded series vanish beyond degree `n`. -/
private def DegreeBound (f : BoundedSeries K) (n : ℕ) : Prop :=
  ∀ i, n < i → coeff i f = 0

variable {f g : BoundedSeries K} {n m : ℕ}

private theorem DegreeBound.isPolynomial (hf : DegreeBound f n) : IsPolynomial f :=
  isPolynomial_iff_coeff.mpr ⟨n + 1, hf⟩

private theorem DegreeBound.mono (hf : DegreeBound f n) (h : n ≤ m) : DegreeBound f m :=
  fun i hi => hf i (h.trans_lt hi)

private theorem DegreeBound.sub (hf : DegreeBound f n) (hg : DegreeBound g n) : DegreeBound (f - g) n :=
  fun i hi => by rw [map_sub, hf i hi, hg i hi, sub_self]

private theorem DegreeBound.mul (hf : DegreeBound f n) (hg : DegreeBound g m) :
    DegreeBound (f * g) (n + m) := by
  change PowerSeries.HasDegreeLE (toPowerSeries (f * g)) _
  rw [map_mul]
  exact PowerSeries.HasDegreeLE.mul hf hg

private theorem DegreeBound.pow (hf : DegreeBound f n) (k : ℕ) : DegreeBound (f ^ k) (n * k) := by
  change PowerSeries.HasDegreeLE (toPowerSeries (f ^ k)) _
  rw [map_pow]
  exact PowerSeries.HasDegreeLE.pow hf k

private def head (f : BoundedSeries K) (n : ℕ) : BoundedSeries K :=
  ofPolynomial (PowerSeries.trunc (n + 1) (toPowerSeries f))

private theorem coeff_head (i : ℕ) : coeff i (head f n) = if i ≤ n then coeff i f else 0 := by
  simp only [head, coeff_ofPolynomial, PowerSeries.coeff_trunc, Nat.lt_succ_iff]
  rfl

private theorem deg_head (f : BoundedSeries K) (n : ℕ) : DegreeBound (head f n) n :=
  fun i hi => by rw [coeff_head, ite_eq_right hi.not_ge]

private theorem unit_trans (h : ‖f‖ = 1) (h' : ‖f - g‖ < 1) : ‖g‖ = 1 :=
  (Ultrametric.norm_eq (by rwa [norm_sub_rev, h])).trans h

private theorem trim {f : BoundedSeries K} (hf : IsPolynomial f) (hf1 : ‖f‖ = 1) :
    ∃ d F, DegreeBound F d ∧ ‖coeff d F‖ = 1 ∧ ‖F‖ = 1 ∧ ‖f - F‖ < 1 := by
  -- Take the last coefficient of norm 1.
  let s := {i | 1 ≤ ‖coeff i f‖}
  have hb : BddAbove s := by
    obtain ⟨n, hn⟩ := isPolynomial_iff_coeff.mp hf
    refine ⟨n, fun i hi => le_of_not_gt fun h => ?_⟩
    change 1 ≤ ‖coeff i f‖ at hi
    rw [hn i h.le, norm_zero] at hi
    exact not_le.mpr zero_lt_one hi
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt hf.isTate.norm_lt_iff.mpr (not_lt.mpr hf1.ge))
    exact ⟨i, not_lt.mp hi⟩
  let d := sSup s
  have he : ‖coeff d (head f d)‖ = 1 := by
    rw [coeff_head, ite_eq_left le_rfl]
    exact le_antisymm ((norm_coeff_le f d).trans hf1.le) (Nat.sSup_mem hne hb)
  have hs : ‖f - head f d‖ < 1 := by
    refine (hf.sub (deg_head _ _).isPolynomial).isTate.norm_lt_iff.mpr fun i => ?_
    rw [map_sub, coeff_head]; split
    · simp
    · rename_i hi
      rw [sub_zero]; exact lt_of_not_ge fun h => hi (le_csSup hb h)
  exact ⟨d, _, deg_head _ d, he, unit_trans hf1 hs, hs⟩

private theorem eventually_degreeBound {f : BoundedSeries K} (hf : IsPolynomial f) :
    ∀ᶠ n in atTop, DegreeBound f n := by
  obtain ⟨n, hn⟩ := isPolynomial_iff_coeff.mp hf
  exact (eventually_ge_atTop n).mono fun _ h i hi => hn i (h.trans hi.le)

/-- Evaluation of a linearized polynomial. -/
def additiveCombination (p : ℕ) {R : Type*} [CommRing R] (s : Finset ℕ) (P : ℕ → R) (z : R) : R :=
  ∑ i ∈ s, P i * z ^ p ^ i

/-- An additive relation with polynomial coefficients of norm one and polynomial
right-hand side. The error has norm at most one, strictly less if `strict` holds. -/
def NormalizedAdditiveRelation (p : ℕ) (strict : Prop) (z : BoundedSeries K) : Prop :=
  ∃ s P, s.Nonempty ∧ (∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1) ∧
    ∃ H, IsPolynomial H ∧ ‖additiveCombination p s P z - H‖ ≤ 1 ∧
      (strict → ‖additiveCombination p s P z - H‖ < 1)

variable {p : ℕ} {strict : Prop} {z : BoundedSeries K}

theorem additiveCombination_map (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : Finset ℕ) (P : ℕ → R) (z : R) :
    additiveCombination p s (φ ∘ P) (φ z) = φ (additiveCombination p s P z) := by
  simp [additiveCombination]

theorem additiveCombination_mem {R : Type*} [CommRing R] {s : Finset ℕ} {P : ℕ → R} {T : Subring R}
    (p : ℕ) (h : ∀ i ∈ s, P i ∈ T) {z : R} (hz : z ∈ T) : additiveCombination p s P z ∈ T :=
  sum_mem fun i hi => mul_mem (h i hi) (pow_mem hz _)

theorem additiveCombination_sub (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (s : Finset ℕ) (P : ℕ → R) (z a : R) :
    additiveCombination p s P (z - a) = additiveCombination p s P z - additiveCombination p s P a := by
  simp only [additiveCombination, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

variable [Fact p.Prime] [CharP K p]

theorem NormalizedAdditiveRelation.sub (hz : NormalizedAdditiveRelation p strict z)
    {a : BoundedSeries K} (ha : IsPolynomial a) :
    NormalizedAdditiveRelation p strict (z - a) := by
  obtain ⟨s, P, hs, hP, H, hH, h⟩ := hz
  have hp := additiveCombination_mem (T := polynomialSubring) p (fun i hi => (hP i hi).1) ha
  refine ⟨s, P, hs, hP, _, hH.sub hp, ?_⟩
  rwa [additiveCombination_sub, sub_sub_sub_cancel_right]

private theorem near_min {α : Type*} [Nonempty α] (v : α → ℝ) (h : ∀ a, 1 ≤ v a)
    {δ : ℝ} (hδ : δ < 1) : ∃ a, ∀ b, δ * v a < v b := by
  rcases le_or_gt δ 0 with hd | hd
  · let a := Classical.ofNonempty (α := α)
    exact ⟨a, fun b => lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg hd (zero_le_one.trans (h a))) (zero_lt_one.trans_le (h b))⟩
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt
    (show iInf v < iInf v / δ from
      (lt_div_iff₀ hd).mpr (mul_lt_of_lt_one_right (zero_lt_one.trans_le (le_ciInf h)) hδ))
  refine ⟨a, fun b => ((lt_div_iff₀' hd).mp ha).trans_le (ciInf_le ?_ b)⟩
  exact ⟨1, by rintro _ ⟨x, rfl⟩; exact h x⟩

/-- If no polynomial approximates up to error 1, after subtracting a
polynomial the series has zero coefficients up to `N`, yet `F u^q` agrees
to leading order with a polynomial of degree at most `deg F + N q`. -/
private theorem tail_degree_bound (hz : NormalizedAdditiveRelation p strict z)
    (hno : ∀ a : BoundedSeries K, IsPolynomial a → 1 < ‖z - a‖) :
    ∃ (a : BoundedSeries K), IsPolynomial a ∧
      ∃ N, (∀ i ≤ N, coeff i (z - a) = 0) ∧
        ∃ j d F, DegreeBound F d ∧ ‖F‖ = 1 ∧ ‖coeff d F‖ = 1 ∧
          ∃ G, DegreeBound G (d + N * p ^ j) ∧
            ‖F * (z - a) ^ p ^ j - G‖ < ‖z - a‖ ^ p ^ j := by
  obtain ⟨s, P, hs, hP, H, hH, herr, _⟩ := hz
  let j := s.max' hs
  have hj : j ∈ s := Finset.max'_mem s hs
  let q := p ^ j
  have hp := (Fact.out : p.Prime)
  have hq : 0 < q := pow_pos hp.pos _
  let t := s.erase j
  have ht : t ⊆ s := Finset.erase_subset _ _
  have hlt (i : ℕ) (hi : i ∈ t) : p ^ i < q :=
    pow_lt_pow_right₀ hp.one_lt (lt_of_le_of_ne (Finset.le_max' s i (ht hi))
      (Finset.mem_erase.mp hi).1)
  obtain ⟨d, F, hFd, hFc, hF, hδ⟩ := trim (hP j hj).1 (hP j hj).2
  -- Translations near enough to minimal norm to make trimming harmless.
  obtain ⟨a, ha⟩ := near_min (fun a : (polynomialSubring : Subring (BoundedSeries K)) => ‖z - a‖ ^ q)
    (fun a => one_le_pow₀ (hno _ a.property).le) hδ
  let w := z - a
  let G := H - additiveCombination p s P (a : BoundedSeries K)
  have he : ‖additiveCombination p s P w - G‖ ≤ 1 := by
    unfold w G
    rwa [additiveCombination_sub, sub_sub_sub_cancel_right]
  have hg : IsPolynomial G := hH.sub (additiveCombination_mem
      (T := polynomialSubring) p (fun i hi => (hP i hi).1) a.property)
  obtain ⟨N, hN, hg⟩ := (((eventually_all_finset t).mpr
    (fun i hi => eventually_degreeBound (hP i (ht hi)).1)).and (eventually_degreeBound hg)).exists
  let T := head w N
  have hT : DegreeBound T N := deg_head _ _
  have hpoly : IsPolynomial ((a : BoundedSeries K) + T) :=
    polynomialSubring.add_mem a.property hT.isPolynomial
  refine ⟨_, hpoly, N, ?_, j, d, F, hFd, hF, hFc, G - additiveCombination p t P T - F * T ^ q, ?_, ?_⟩
  · intro i hi
    rw [← sub_sub, map_sub, coeff_head, ite_eq_left hi]
    exact sub_self _
  · have hdeg : DegreeBound (additiveCombination p t P T) (d + N * q) := by
      intro k hk
      rw [additiveCombination, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hn : N + N * p ^ i ≤ N * q := by
        rw [add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (hlt i hi)
      exact (hN i hi).mul (hT.pow _) k ((hn.trans (Nat.le_add_left ..)).trans_lt hk)
    have hng : N ≤ d + N * q :=
      (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_add_left ..)
    exact ((hg.mono hng).sub hdeg).sub (hFd.mul (hT.pow q))
  · -- The highest Frobenius term dominates.
    rw [← sub_sub]
    let u := w - T
    have hu : 1 < ‖u‖ := by simpa only [← sub_sub] using hno _ hpoly
    have he2 : ‖(P j - F) * w ^ q‖ < ‖u‖ ^ q := by
      rw [norm_mul, norm_pow]
      simpa only [← sub_sub] using ha ⟨_, hpoly⟩
    have he3 : ‖additiveCombination p t P u‖ < ‖u‖ ^ q := by
      have hpos := pow_pos (zero_lt_one.trans hu) q
      apply Ultrametric.sum_lt hpos
      intro i hi
      rw [norm_mul, norm_pow, (hP i (ht hi)).2, one_mul]
      exact pow_lt_pow_right₀ hu (hlt i hi)
    have e : additiveCombination p t P w + P j * w ^ q = additiveCombination p s P w :=
      Finset.sum_erase_add _ _ hj
    have e' : F * u ^ q - (G - additiveCombination p t P T - F * T ^ q) =
        additiveCombination p s P w - G - (P j - F) * w ^ q - additiveCombination p t P u := by
      unfold u
      rw [additiveCombination_sub p t P w T, ← e,
        show (w - T) ^ q = w ^ q - T ^ q from sub_pow_char_pow ..,
        mul_sub, sub_mul]
      abel
    change ‖F * u ^ q - _‖ < ‖u‖ ^ q
    rw [e']
    have : 1 < ‖u‖ ^ q := one_lt_pow₀ hu hq.ne'
    exact Ultrametric.sub_lt (Ultrametric.sub_lt (he.trans_lt this) he2) he3

/-! ## Sparse reduction and polynomial approximation -/

/-- The translation difference `w(X + Y) - w(X)` is polynomial in `X`. -/
def PolynomialTranslationDifference {R : Type*} [CommRing R] (w : PowerSeries R) : Prop :=
  PowerSeries.IsPolynomial (PowerSeries.translate w - PowerSeries.map PowerSeries.C w)

theorem PolynomialTranslationDifference.add_polynomial {R : Type*} [CommRing R] {w v : PowerSeries R}
    (h : PolynomialTranslationDifference w) (hv : PowerSeries.IsPolynomial v) :
    PolynomialTranslationDifference (w + v) := by
  unfold PolynomialTranslationDifference
  rw [map_add, map_add, add_sub_add_comm]
  exact h.add (hv.translate.sub (hv.map _))

/-- Sparseness at the large scales (and at scale 1 in strict mode). -/
structure SparseReduction (strict : Prop) (z : BoundedSeries K) : Prop where
  rescale_of_one_lt_norm (a) : IsPolynomial a → 1 < ‖z - a‖ →
    ∃ c : K, ‖C c * (z - a)‖ = 1 ∧ PolynomialTranslationDifference (reduceCoeff (C c * (z - a)))
  of_norm_le_one (hs : strict) (a) :
    IsPolynomial a → ‖z - a‖ ≤ 1 → PolynomialTranslationDifference (reduceCoeff (z - a))

section

private theorem sparse_degree (p : ℕ) [Fact p.Prime] {R : Type u} [Field R] [CharP R p]
    {d N j : ℕ} {F v : PowerSeries R} (hF : PowerSeries.IsPolynomial F)
    (hd : PowerSeries.coeff d F ≠ 0) (hv : PolynomialTranslationDifference v)
    (hN : ∀ i ≤ N, PowerSeries.coeff i v = 0)
    (hg : PowerSeries.HasDegreeLE (F * v ^ p ^ j) (d + N * p ^ j)) :
    F * v ^ p ^ j = 0 := by
  have hf : F ≠ 0 := fun h => hd (by rw [h, map_zero])
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨v, rfl⟩ := Decimation.isPolynomial_of_mul_pow (p := p) hv hF hf hg.isPolynomial
  obtain ⟨f, rfl⟩ := hF
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, Polynomial.coe_zero])
  by_cases h : v = 0
  · rw [h, Polynomial.coe_zero, zero_pow hq.ne', mul_zero]
  rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, PowerSeries.hasDegreeLE_coe,
    Polynomial.natDegree_mul hf0 (pow_ne_zero _ h), Polynomial.natDegree_pow,
    Nat.mul_comm _ v.natDegree] at hg
  rw [Polynomial.coeff_coe] at hd
  have hgt : N < v.natDegree := lt_of_not_ge fun hle =>
    Polynomial.leadingCoeff_ne_zero.mpr h (by simpa using hN _ hle)
  exact (not_lt.mpr hg (add_lt_add_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hd)
    (mul_lt_mul_of_pos_right hgt hq))).elim

/-- At all scales >1, sparseness converts the degree estimate from `tail_degree_bound`
into polynomial approximation to error 1. -/
theorem NormalizedAdditiveRelation.exists_approximation (hz : NormalizedAdditiveRelation p strict z)
    (h : SparseReduction strict z) :
    ∃ a, IsPolynomial a ∧ ‖z - a‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨a, ha, N, hN, j, d, F, hF, hF1, hd, G, hG, herr⟩ := tail_degree_bound hz hn
  obtain ⟨c, hv, hs⟩ := h.rescale_of_one_lt_norm a ha (hn a ha)
  let v := C c * (z - a)
  let q := p ^ j
  let H := C (c ^ q) * G
  have he : ‖F * v ^ q - H‖ < 1 := by
    unfold v H
    rw [mul_pow, mul_left_comm, map_pow, ← mul_sub, norm_mul, norm_pow]
    rw [norm_mul] at hv
    have hp : 0 < ‖C c‖ := pos_of_mul_pos_left (hv.symm ▸ zero_lt_one) (norm_nonneg _)
    calc
      _ < ‖C c‖ ^ q * ‖z - a‖ ^ q :=
        mul_lt_mul_of_pos_left herr (pow_pos hp _)
      _ = 1 := by rw [← mul_pow, hv, one_pow]
  have hvq : ‖v ^ q‖ = 1 := by rw [norm_pow, hv, one_pow]
  have hfv : ‖F * v ^ q‖ = 1 := by rw [norm_mul, hF1, hvq, one_mul]
  have hH : ‖H‖ = 1 := unit_trans hfv he
  have hr : reduceCoeff F * reduceCoeff v ^ q = reduceCoeff H := by
    rw [← reduceCoeff_pow hv.le, ← reduceCoeff_mul hF1.le hvq.le]
    exact reduceCoeff_eq_of_norm_sub_lt he
  have hh : IsPolynomial H := (isPolynomial_C _).mul hG.isPolynomial
  apply hh.isTate.reduceCoeff_ne_zero.mpr hH
  rw [← hr]
  apply sparse_degree p (d := d) (N := N) hF.isPolynomial.reduceCoeff _ hs
  · intro i hi
    rw [coeff_reduceCoeff hv.le, coeff_C_mul, hN i hi, mul_zero, Reduction.residue_zero]
  · rw [hr]
    intro i hi
    rw [coeff_reduceCoeff hH.le, coeff_C_mul, hG i hi, mul_zero, Reduction.residue_zero]
  · rw [coeff_reduceCoeff hF1.le]
    exact Reduction.residue_ne_zero.mpr hd

end

/-- Gain a relation after applying a substitution. Here we only need the
right-hand side to become polynomial under the substitution. -/
theorem normalizedAdditiveRelation_twistedMap (A : AdditiveSubstitution.Integral p K)
    {s : Finset ℕ} {P : ℕ → BoundedSeries K}
    (hs : s.Nonempty) (hP : ∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1)
    {H : BoundedSeries K} (hH : H ∈ A.polynomialSubring)
    (h : ‖additiveCombination p s P z - H‖ ≤ 1) (hs' : strict → ‖additiveCombination p s P z - H‖ < 1) :
    NormalizedAdditiveRelation p strict (A.twistedMap z) := by
  refine ⟨s, A.twistedMap ∘ P, hs, fun i hi => ?_, A.twistedMap H, hH, ?_⟩
  · obtain ⟨ha, hb⟩ := hP i hi
    exact ⟨A.mem_polynomialSubring ha, by simp [hb]⟩
  · rw [additiveCombination_map, ← map_sub, A.norm_twistedMap]
    exact ⟨pow_le_one₀ (norm_nonneg _) h, fun hstrict =>
      pow_lt_one₀ (norm_nonneg _) (hs' hstrict) A.q_ne_zero⟩

theorem NormalizedAdditiveRelation.twistedMap (hz : NormalizedAdditiveRelation p strict z)
    (A : AdditiveSubstitution.Integral p K) :
    NormalizedAdditiveRelation p strict (A.twistedMap z) := by
  obtain ⟨s, P, hs, hP, H, hH, h, hs'⟩ := hz
  exact normalizedAdditiveRelation_twistedMap A hs hP (A.mem_polynomialSubring hH) h hs'

theorem reduceCoeff_sum_mul_pow {s : Finset ℕ} {P : ℕ → BoundedSeries K} (e : ℕ → ℕ)
    (hP : ∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1) (hz : ‖z‖ ≤ 1) :
    reduceCoeff (∑ i ∈ s, P i * z ^ e i) = ∑ i ∈ s, reduceCoeff (P i) * reduceCoeff z ^ e i := by
  have ht i : ‖z ^ e i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  rw [reduceCoeff_sum]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [reduceCoeff_mul (hP i hi).2.le (ht i), reduceCoeff_pow hz]
  · intro i hi
    rw [norm_mul, (hP i hi).2, one_mul]
    exact ht i

omit [CharP K p] in
/-- For a strict relation, vanishing of the reduction implies the norm is
strictly less than one. After factoring out the lowest Frobenius power,
the remaining factor has nonzero reduction. -/
theorem NormalizedAdditiveRelation.norm_lt_one_of_reduceCoeff_eq_zero
    (hz : NormalizedAdditiveRelation p strict z) (hstrict : strict) (hle : ‖z‖ ≤ 1)
    (hr : reduceCoeff z = 0) : ‖z‖ < 1 := by
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨s, P, hs, hP, H, hH, _, h⟩ := hz
  specialize h hstrict
  let j := s.min' hs
  have hj := Finset.min'_mem s hs
  let q := p ^ j
  let F := ∑ i ∈ s, P i * z ^ (p ^ i - q)
  have hp := (Fact.out : p.Prime)
  have hL : ‖additiveCombination p s P z‖ = 1 := by
    have : additiveCombination p s P z = F * z ^ q := by
      unfold F additiveCombination
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hqi : q ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Finset.min'_le s i hi)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hqi]
    rw [this, norm_mul, norm_pow, he, one_pow, mul_one]
    apply norm_eq_of_reduceCoeff_ne_zero
    unfold F
    rw [reduceCoeff_sum_mul_pow (fun i => p ^ i - q) hP hle, hr, Finset.sum_eq_single_of_mem j hj]
    · rw [show p ^ j - q = 0 from Nat.sub_self q, pow_zero, mul_one]
      exact (hP j hj).1.isTate.reduceCoeff_ne_zero.mpr (hP j hj).2
    · intro i hi hne
      have hlt : q < p ^ i := pow_lt_pow_right₀ hp.one_lt
        (lt_of_le_of_ne (Finset.min'_le s i hi) (Ne.symm hne))
      rw [zero_pow (Nat.sub_pos_of_lt hlt).ne', mul_zero]
  have : ‖H‖ = 1 := unit_trans hL h
  apply hH.isTate.reduceCoeff_ne_zero.mpr this
  rw [← reduceCoeff_eq_of_norm_sub_lt h, additiveCombination, reduceCoeff_sum_mul_pow (p ^ ·) hP hle, hr]
  exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

variable {ι : Type} [Finite ι] {x : ι → ResidueRing K}

/-- In strict mode, after a substitution the reduction is polynomial. -/
theorem NormalizedAdditiveRelation.exists_polynomial_reduction
    (hz : NormalizedAdditiveRelation p strict z) (hx : IsPBasis p x) (hstrict : strict)
    (hle : ‖z‖ ≤ 1) (hsparse : PolynomialTranslationDifference (reduceCoeff z)) :
    ∃ A : AdditiveSubstitution.Integral p K, PowerSeries.IsPolynomial (reduceCoeff (A.twistedMap z)) := by
  obtain ⟨s, P, hs, hP, H, hH, _, h⟩ := hz
  have e : additiveCombination p s (reduceCoeff ∘ P) (reduceCoeff z) = reduceCoeff H :=
    (reduceCoeff_sum_mul_pow (p ^ ·) hP hle).symm.trans (reduceCoeff_eq_of_norm_sub_lt (h hstrict))
  have hpoly : PowerSeries.IsPolynomial (additiveCombination p s (reduceCoeff ∘ P) (reduceCoeff z)) :=
      e.symm ▸ hH.reduceCoeff
  obtain ⟨i, hi⟩ := hs
  have hne : reduceCoeff (P i) ≠ 0 := (hP i hi).1.isTate.reduceCoeff_ne_zero.mpr (hP i hi).2
  obtain ⟨B, hB⟩ :=
    Decimation.exists_substitution_of_additive_relation hx hsparse (fun j hj => (hP j hj).1.reduceCoeff)
    ⟨i, hi, hne⟩ hpoly
  obtain ⟨A, rfl⟩ := AdditiveSubstitution.Integral.exists_reduction B
  exact ⟨A, by rw [A.reduceCoeff_twistedMap]; exact hB⟩

/-- Given a relation and sparseness at all large scales, find a substitution
bringing the series within 1 of a polynomial (strictly, in strict mode). -/
theorem NormalizedAdditiveRelation.exists_polynomial_approximation (hx : IsPBasis p x)
    (hz : NormalizedAdditiveRelation p strict z) (h : SparseReduction strict z) :
    ∃ (A : AdditiveSubstitution.Integral p K) (b : BoundedSeries K), IsPolynomial b ∧
      ‖A.twistedMap z - b‖ ≤ 1 ∧ (strict → ‖A.twistedMap z - b‖ < 1) := by
  obtain ⟨a, ha, hle⟩ := hz.exists_approximation h
  by_cases hs : strict
  · have hu := hz.sub ha
    obtain ⟨A, hA⟩ := hu.exists_polynomial_reduction hx hs hle (h.of_norm_le_one hs _ ha hle)
    obtain ⟨b, hb, hr, hp⟩ := exists_reduceCoeff_isPolynomial hA
    have hle' := A.norm_twistedMap_le_one hle
    have hlt : ‖A.twistedMap z - (A.twistedMap a + b)‖ < 1 := by
      rw [← sub_sub, ← map_sub]
      exact ((hu.twistedMap A).sub hp).norm_lt_one_of_reduceCoeff_eq_zero hs (Ultrametric.sub hle' hb)
        (by rw [reduceCoeff_sub hle' hb, hr, sub_self])
    exact ⟨A, _, polynomialSubring.add_mem (A.mem_polynomialSubring ha) hp, hlt.le, fun _ => hlt⟩
  · exact ⟨AdditiveSubstitution.Integral.id p K, a, ha, by simpa, fun h' => False.elim (hs h')⟩

end Truncation

/-! ## Normalization at the infimum of the approximation errors -/

variable {z : BoundedSeries K} {a : K} {p : ℕ} [Fact p.Prime]

private theorem scale_relation [AllRadii K] (hz : ApproximateAdditiveRelation p z)
    (ha : 0 < ‖a‖) (hle : ‖a‖ ≤ 1) :
    ∃ s P, (∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ ≤ 1) ∧
      (∃ j ∈ s, ‖P j‖ = 1) ∧ ‖additiveCombination p s P (C a * z)‖ ≤ ‖a‖ := by
  obtain ⟨s, P, hP, ⟨j, hj, hj1⟩, h⟩ := hz
  let Q i := P i * (C a⁻¹) ^ p ^ i
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image s (fun i => ‖Q i‖) ⟨j, hj⟩
  have hk' : ‖a‖⁻¹ ≤ ‖Q k‖ := by
    refine le_trans ?_ (hm j hj)
    unfold Q
    rw [norm_mul, norm_pow, norm_C, norm_inv, hj1, one_mul]
    exact le_self_pow₀ ((one_le_inv₀ ha).mpr hle)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hp := (inv_pos.mpr ha).trans_le hk'
  obtain ⟨b, hb⟩ : ∃ b : K, ‖b‖ = ‖Q k‖⁻¹ :=
    AllRadii.exists_norm_eq _ (inv_pos.mpr hp)
  refine ⟨s, fun i => C b * Q i, fun i hi => ⟨?_, ?_⟩, ⟨k, hk, ?_⟩, ?_⟩
  · exact (isPolynomial_C b).mul ((hP i hi).2.mul ((isPolynomial_C _).pow _))
  · rw [norm_mul, norm_C]
    rw [hb, inv_mul_le_iff₀ hp, mul_one]
    exact hm i hi
  · rw [norm_mul, norm_C]
    rw [hb, inv_mul_cancel₀ hp.ne']
  · unfold additiveCombination Q
    simp only [mul_assoc, ← mul_pow, ← mul_assoc (C _) (C _), ← map_mul,
      inv_mul_cancel₀ (norm_pos_iff.mp ha), map_one, one_mul, ← Finset.mul_sum]
    rw [norm_mul, norm_C]
    rw [hb]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hp.le) h).trans
      ((inv_le_comm₀ hp ha).mpr hk')

variable [CharP K p]

/-- Throw away terms with strictly smaller coefficients. Near the unit
scale those terms give values of norm strictly less than one; the same is
true near a substitution-polynomial after subtracting a substitution-polynomial. -/
theorem exists_normalization_radius [AllRadii K] (hz : ApproximateAdditiveRelation p z)
    (ha : 0 < ‖a‖) (hle : ‖a‖ ≤ 1) :
    ∃ r : ℝ, 1 < r ∧ ∀ (A : AdditiveSubstitution.Integral p K),
      ∀ d ∈ A.polynomialSubring, ‖C a * z - d‖ ≤ r →
      NormalizedAdditiveRelation p (‖a‖ < 1) (A.twistedMap (C a * z)) := by
  obtain ⟨s, P, hP, ⟨j, hj, hj1⟩, h⟩ := scale_relation hz ha hle
  let u := s.filter fun i => ‖P i‖ = 1
  let t := s.filter fun i => ¬ ‖P i‖ = 1
  have hnear : ∀ᶠ r : ℝ in 𝓝 1, ∀ i ∈ t, ‖P i‖ * r ^ p ^ i < 1 := by
    apply (eventually_all_finset t).mpr
    intro i hi
    have hc : ContinuousAt (fun r : ℝ => ‖P i‖ * r ^ p ^ i) 1 := by fun_prop
    apply hc.eventually_lt continuousAt_const
    simpa using lt_of_le_of_ne (hP i (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
  obtain ⟨r, hr, ht⟩ := ((frequently_gt_nhds (1 : ℝ)).and_eventually hnear).exists
  refine ⟨r, hr, fun A d hd hdist => ?_⟩
  let v := C a * z
  have he : ‖additiveCombination p t P (v - d)‖ < 1 := by
    refine Ultrametric.sum_lt zero_lt_one (fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _)
      (norm_nonneg _)).trans_lt (ht i hi)
  have e : additiveCombination p u P v - -additiveCombination p t P d =
      additiveCombination p s P v - additiveCombination p t P (v - d) := by
    have e' : additiveCombination p u P v + additiveCombination p t P v =
        additiveCombination p s P v := Finset.sum_filter_add_sum_filter_not ..
    rw [← e', additiveCombination_sub]; abel
  refine normalizedAdditiveRelation_twistedMap (s := u) (P := P) (z := v)
    (H := -additiveCombination p t P d) A
    ⟨j, Finset.mem_filter.mpr ⟨hj, hj1⟩⟩ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hi1⟩ := Finset.mem_filter.mp hi
    exact ⟨(hP i hi).1, hi1⟩
  · exact A.polynomialSubring.neg_mem (additiveCombination_mem p
      (fun i hi => A.mem_polynomialSubring (hP i (Finset.mem_filter.mp hi).1).1) hd)
  · rw [e]; exact Ultrametric.sub (h.trans hle) he.le
  · intro hs
    rw [e]; exact Ultrametric.sub_lt (h.trans_lt hs) he

variable {τ : K →+*₁ BoundedSeries K} {A : AdditiveSubstitution.Integral p K}
  {ι : Type} [Finite ι] {x : ι → K}

/-- Every rescaling by a small scalar fixed by `τ`, after subtracting a
substitution polynomial to reach the unit ball, has sparse reduction. -/
def SparseRescaling (A : AdditiveSubstitution.Integral p K)
    (τ : K →+*₁ BoundedSeries K) (z : BoundedSeries K) : Prop :=
  ∀ a : K, ‖a‖ < 1 → τ a = C a → ∀ d ∈ A.polynomialSubring, ‖C a * z - d‖ ≤ 1 →
    PolynomialTranslationDifference (reduceCoeff (A.twistedMap (C a * z - d)))

/-- Using projection we can allow arbitrary polynomials as shifts
after applying the substitution. -/
private theorem SparseRescaling.of_polynomial (h : SparseRescaling A τ z) (hx : IsOrthonormalPBasis p x)
    (ha : ‖a‖ < 1) (hfix : τ a = C a)
    {b : BoundedSeries K} (hb : IsPolynomial b) (hle : ‖A.twistedMap (C a * z) - b‖ ≤ 1) :
    PolynomialTranslationDifference (reduceCoeff (A.twistedMap (C a * z) - b)) := by
  obtain ⟨π, hπ⟩ := A.exists_projection hx.pBasis hx.bound
  have hp := hπ.norm_le_one hle
  rw [map_sub, hπ.twistedMap] at hp
  have hd := hπ.mem_polynomialSubring hb
  have e : A.twistedMap (C a * z) - b =
      A.twistedMap (C a * z - π b) + (A.twistedMap (π b) - b) := by rw [map_sub]; abel
  have h1 := A.norm_twistedMap_le_one hp
  have h2 : ‖A.twistedMap (π b) - b‖ ≤ 1 := by
    rw [e] at hle
    simpa using Ultrametric.sub hle h1
  rw [e, reduceCoeff_add h1 h2]
  exact (h a ha hfix _ hd hp).add_polynomial (IsPolynomial.sub hd hb).reduceCoeff

private theorem SparseRescaling.sparseReduction (h : SparseRescaling A τ z) (hx : IsOrthonormalPBasis p x)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : K, ‖c‖ = r ∧ τ c = C c)
    (ha : ‖a‖ ≤ 1) (hfix : τ a = C a) :
    SparseReduction (‖a‖ < 1) (A.twistedMap (C a * z)) where
  of_norm_le_one hs _ := h.of_polynomial hx hs hfix
  rescale_of_one_lt_norm b hb hgt := by
    let w := A.twistedMap (C a * z) - b
    let q := p ^ A.twist
    have hpos := zero_lt_one.trans hgt
    obtain ⟨c, hc, hc'⟩ := hscale (‖w‖⁻¹ ^ ((q : ℝ)⁻¹)) (by positivity)
    have he : ‖c‖ ^ q = ‖w‖⁻¹ := by rw [hc, Real.rpow_inv_natCast_pow (by positivity) A.q_ne_zero]
    have hclt : ‖c‖ < 1 := lt_of_not_ge fun hge =>
      (one_le_pow₀ hge).not_gt (he.trans_lt (inv_lt_one_of_one_lt₀ hgt))
    have hw : ‖C (c ^ q) * w‖ = 1 := by
      rw [norm_mul, norm_C, norm_pow, he, inv_mul_cancel₀ hpos.ne']
    refine ⟨_, hw, ?_⟩
    have e : C (c ^ q) * w = A.twistedMap (C (c * a) * z) - C (c ^ q) * b := by
      rw [map_mul C, mul_assoc, map_mul, A.twistedMap_C]; exact mul_sub ..
    rw [e] at hw ⊢
    have hca : ‖c * a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hclt
    exact h.of_polynomial hx hca (by simp [hc', hfix]) ((isPolynomial_C _).mul hb) hw.le

/-- An approximate additive relation and sparse rescalings give a polynomial
approximation with error at most one after extending the substitution. -/
theorem exists_polynomial_approximation_in_extension [AllRadii K] (hx : IsOrthonormalPBasis p x)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : K, ‖c‖ = r ∧ τ c = C c)
    (hz : ApproximateAdditiveRelation p z)
    (hs : ∀ B : AdditiveSubstitution.Integral p K, A.polynomialSubring ≤ B.polynomialSubring →
      SparseRescaling B τ z) :
    ∃ B : AdditiveSubstitution.Integral p K, A.polynomialSubring ≤ B.polynomialSubring ∧
      ∃ d ∈ B.polynomialSubring, ‖z - d‖ ≤ 1 := by
  by_contra! hn
  let T := {r | ∃ B : AdditiveSubstitution.Integral p K,
    A.polynomialSubring ≤ B.polynomialSubring ∧ ∃ d ∈ B.polynomialSubring, ‖z - d‖ = r}
  let r := sInf T
  have hne : T.Nonempty := ⟨_, A, le_rfl, 0, A.polynomialSubring.zero_mem, rfl⟩
  have hlow : 1 ∈ lowerBounds T := by
    rintro _ ⟨B, hB, d, hd, rfl⟩
    exact (hn B hB d hd).le
  have hr : 1 ≤ r := le_csInf hne (fun _ h => hlow h)
  have hp := zero_lt_one.trans_le hr
  obtain ⟨a, ha, ha'⟩ := hscale r⁻¹ (by positivity)
  have hap : 0 < ‖a‖ := by rw [ha]; positivity
  have hle : ‖a‖ ≤ 1 := ha.trans_le (inv_le_one_of_one_le₀ hr)
  obtain ⟨R, hR, H⟩ := exists_normalization_radius hz hap hle
  obtain ⟨_, ⟨B, hB, d, hd, rfl⟩, hd'⟩ :=
    exists_lt_of_csInf_lt hne (lt_mul_of_one_lt_right hp hR)
  specialize H B _ (B.polynomialSubring.mul_mem (B.C_mem_polynomialSubring a) hd) (by
    rw [← mul_sub, norm_mul, norm_C]
    rw [ha]; exact (inv_mul_le_iff₀ hp).mpr hd'.le)
  obtain ⟨D, b, hb, h1, h2⟩ :=
    H.exists_polynomial_approximation hx.residue ((hs B hB).sparseReduction hx hscale hle ha')
  rw [← B.twistedMap_trans D] at h1 h2
  -- Project to a new substitution-polynomial shift.
  let E := B.trans D
  have hE := hB.trans (B.polynomialSubring_le_trans D)
  obtain ⟨π, hπ⟩ := E.exists_projection hx.pBasis hx.bound
  let d' := C a⁻¹ * π b
  have hd' : d' ∈ E.polynomialSubring :=
    E.polynomialSubring.mul_mem (E.C_mem_polynomialSubring _) (hπ.mem_polynomialSubring hb)
  have e : ‖π (E.twistedMap (C a * z) - b)‖ = ‖a‖ * ‖z - d'‖ := by
    unfold d'
    rw [map_sub, hπ.twistedMap, ← norm_C a, ← norm_mul, mul_sub, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ (norm_pos_iff.mp hap), map_one, one_mul]
  have he := hπ.norm_le_one h1
  rw [e] at he
  have hlt : ‖a‖ < 1 := (lt_mul_of_one_lt_right hap (hn E hE d' hd')).trans_le he
  apply (h2 hlt).not_ge
  refine le_trans ?_ (hπ.norm_le _)
  rw [e]
  have hr' : r ≤ ‖z - d'‖ := csInf_le ⟨_, hlow⟩ ⟨E, hE, d', hd', rfl⟩
  exact one_le_pow₀ (by simpa [ha, le_inv_mul_iff₀ hp])

end OAI.AlgebraicGeometry.Resolution.Arcs
