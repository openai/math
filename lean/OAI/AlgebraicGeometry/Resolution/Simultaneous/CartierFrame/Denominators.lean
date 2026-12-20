module

public import OAI.RingTheory.Frobenius.PBasis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.Perfect
import OAI.RingTheory.Frobenius.Span
import Mathlib.Algebra.CharP.Algebra

/-!
# Denominators for Cartier coefficients

A common denominator clears all Cartier coefficients of every element of the
coordinate ring. Its square also clears the coefficients of any element whose
denominator divides that square. This bound is stable under iteration.

Over a perfect field of positive characteristic a denominator exists for any
p-basis of the fraction field of a finite type domain. It suffices to test
p-monomials in a finite set of algebra generators.
-/

open OAI.RingTheory.Frobenius

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι : Type*} [Finite ι] {p : ℕ} {x : ι → K}

/-- Multiplication by `d` places all Cartier coefficients of elements of `A` in `A`. -/
def IsDenominator (A : Subalgebra k K) (hx : IsPBasis p x) (d : K) : Prop :=
  ∀ ⦃f⦄, f ∈ A → ∀ i, d * hx.coeff f i ∈ A

variable {A : Subalgebra k K} {hx : IsPBasis p x} {d : K}

theorem IsDenominator.mul (hc : IsDenominator A hx d) {e : K} (he : e ∈ A) : IsDenominator A hx (d * e) := by
  intro f hf i
  rw [mul_comm d e, mul_assoc]
  exact mul_mem he (hc hf i)

/-- A denominator sends every element whose p-th power lies in the ring back into it. -/
theorem IsDenominator.mul_mem_of_pow_mem [NeZero p] (hc : IsDenominator A hx d) {f : K} (hf : f ^ p ∈ A) :
    d * f ∈ A := by
  classical
  simpa only [hx.coeff_pow, Pi.single_eq_same] using hc hf 0

/-- Cartier stability with twice the denominator exponent. -/
theorem IsDenominator.sq_mul_coeff_mem [Fact (1 < p)] (hc : IsDenominator A hx d) (hd : d ∈ A)
    {f : K} (hf : d ^ 2 * f ∈ A) (i) : d ^ 2 * hx.coeff f i ∈ A := by
  have hp : 2 ≤ p := Fact.out (p := 1 < p)
  have hf' : d ^ p * f ∈ A := by
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hp] using mul_mem (pow_mem hd (p - 2)) hf
  simpa only [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, pow_two] using hc hf' i

/-- Denominator criterion in terms of expansions in `A`. -/
theorem isDenominator_iff_exists_pSum {y : ι → A} (hy : IsPBasis p (fun i => (y i : K))) (a : A) :
    IsDenominator A hy a ↔ ∀ f : A, ∃ c, pSum p y c = a ^ p * f := by
  constructor
  · intro h f
    let c (e : ι → Fin p) : A := ⟨a * hy.coeff f e, h f.prop e⟩
    refine ⟨c, Subtype.ext ?_⟩
    change A.val (pSum p y c) = (a : K) ^ p * (f : K)
    rw [map_pSum]
    change pSum p (fun i => (y i : K)) ((a : K) • hy.coeff f) = _
    rw [pSum_smul, hy.pSum_coeff]
  · intro h f hf e
    obtain ⟨c, hc⟩ := h ⟨f, hf⟩
    have h' := congrArg A.val hc
    rw [map_pSum] at h'
    change pSum p (fun i => (y i : K)) (fun e => (c e : K)) = (a : K) ^ p * f at h'
    have h'' := congrArg hy.coeff h'
    rw [hy.coeff_pSum, hy.coeff_pow_mul] at h''
    have h''' : (c e : K) = (a : K) * hy.coeff f e := congrFun h'' e
    rw [← h''']
    exact (c e).prop

theorem isDenominator_one_iff {y : ι → A} (hy : IsPBasis p (fun i => (y i : K))) :
    IsDenominator A hy 1 ↔ IsPBasis p y := by
  have h : IsPIndependent p y :=
    IsPIndependent.of_map A.val hy.independent Subtype.val_injective
  rw [isPBasis_iff, and_iff_right h]
  change IsDenominator A hy 1 ↔ ∀ f : A, ∃ c, pSum p y c = f
  simpa only [Subalgebra.coe_one, one_pow, one_mul] using isDenominator_iff_exists_pSum hy 1

end

/-! ## Existence on a finite type domain -/

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- Algebra generators over a perfect ring are also a p-spanning tuple. -/
theorem isPSpanning_of_adjoin {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [NeZero p] [IsFrobeniusExponent S p] [PerfectRing R p] {y : ι → S}
    (h : Algebra.adjoin R (Set.range y) = ⊤) : IsPSpanning p y := by
  intro b
  change b ∈ pSpan p y
  have hb : b ∈ Algebra.adjoin R (Set.range y) := by rw [h]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem _ hb => obtain ⟨i, rfl⟩ := hb; exact mem_pSpan_self p y i
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).2 r
    rw [map_pow]
    exact pow_mem_pSpan _ _ _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {x : ι → K} {d : K}

/-- Enough to clear Cartier coefficients of the p-monomials in any p-spanning tuple.
Indeed, Cartier is additive and satisfies `C(a^p * f) = a * C(f)`. -/
theorem isDenominator_of_isPSpanning {p : ℕ} [IsFrobeniusExponent K p] {hx : IsPBasis p x}
    {y : κ → A} (hy : IsPSpanning p y)
    (h : ∀ e i, d * hx.coeff (pMonomial (p := p) y e : A) i ∈ A) : IsDenominator A hx d := by
  intro f hf i
  obtain ⟨a, ha⟩ := hy ⟨f, hf⟩
  have he : A.val (pSum p y a) = f := congrArg A.val ha
  let := Fintype.ofFinite (κ → Fin p)
  rw [← he, pSum_eq, map_sum, hx.coeff_sum, Finset.sum_apply, Finset.mul_sum]
  refine sum_mem fun e _ => ?_
  rw [map_mul, map_pow, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_mem (a e).prop (h e i)

variable (A) [IsFractionRing A K]

theorem exists_common_denominator {s : Set K} (hs : s.Finite) :
    ∃ a ∈ A, a ≠ 0 ∧ ∀ f ∈ s, a * f ∈ A := by
  obtain ⟨⟨a, hne⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    hs.toFinset
  refine ⟨a, a.prop, fun h => nonZeroDivisors.ne_zero hne (Subtype.ext h), fun f hf => ?_⟩
  obtain ⟨b, hb⟩ := ha f (hs.mem_toFinset.mpr hf)
  exact (show (b : K) = (a : K) * f from hb) ▸ b.prop

variable [Algebra.FiniteType k A] [PerfectField k] [Fact (ringChar k).Prime]

/-- A clearing denominator exists by finiteness of Frobenius. -/
theorem exists_denominator (hx : IsPBasis (ringChar k) x) : ∃ d ∈ A, d ≠ 0 ∧ IsDenominator A hx d := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := charP_of_injective_algebraMap (algebraMap k A).injective (ringChar k)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let y (i : s) : A := i
  have hy : IsPSpanning (ringChar k) y := by
    apply isPSpanning_of_adjoin (R := k)
    simpa [y] using hs
  let f (j : (s → Fin (ringChar k)) × (ι → Fin (ringChar k))) : K :=
    hx.coeff (pMonomial y j.1 : A) j.2
  obtain ⟨d, hd, hne, hm⟩ := exists_common_denominator A (Set.finite_range f)
  exact ⟨d, hd, hne, isDenominator_of_isPSpanning hy (fun e i => hm _ (Set.mem_range_self (e, i)))⟩

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
