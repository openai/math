module

public import OAI.NumberTheory.Langlands.Dimension

import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Adjacent dimensions

Coheight decreases by one for adjacent primes in an algebra of finite
expansion over a field. After quotiening by the first prime we reduce by
Noether normalization and going down to the polynomial case. There the
second prime is principal; use Krull's height theorem.
-/

@[expose] public section

open OAI.NumberTheory.Langlands

open Function
open Order hiding Ideal

variable {k R : Type} [Field k] [CommRing R]


private lemma OAI.NumberTheory.Langlands.height_maxPoly (n : ℕ) (P : Ideal (MvPolynomial (Fin n) k)) [P.IsMaximal] :
    P.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (I := P) Ideal.IsPrime.ne_top'
    simpa [← WithBot.coe_zero] using h
  | succ n ih =>
    let A := MvPolynomial (Fin n) k
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have : (P.map e).IsMaximal := Ideal.map_isMaximal_of_equiv _
    have : ((P.map e).under A).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing (P.map e)
    rw [← e.height_map P,
      Polynomial.height_eq_height_add_one ((P.map e).under A) (P.map e), ih, Nat.cast_succ]

private lemma OAI.NumberTheory.Langlands.principal_of_covBy [IsDomain R] [UniqueFactorizationMonoid R]
    (p : PrimeSpectrum R) (h : ⊥ ⋖ p) :
    ∃ a, p.asIdeal = Ideal.span {a} := by
  obtain ⟨a, ha, ha'⟩ := p.isPrime.exists_mem_prime_of_ne_bot
    (show ⊥ < p.asIdeal from h.lt).ne'
  let q : PrimeSpectrum R := ⟨_, (Ideal.span_singleton_prime ha'.ne_zero).mpr ha'⟩
  have h₁ : ⊥ < q := by
    show ⊥ < Ideal.span {a}
    exact bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp ha'.ne_zero)
  have h₂ : q ≤ p := (Ideal.span_singleton_le_iff_mem _).mpr ha
  have e : q = p := h₂.eq_of_not_lt (h.2 h₁)
  exact ⟨a, e ▸ rfl⟩


private lemma OAI.NumberTheory.Langlands.coheight_poly (n : ℕ) (p : PrimeSpectrum (MvPolynomial (Fin n) k))
    (h : ⊥ ⋖ p) :
    coheight (⊥ : PrimeSpectrum (MvPolynomial (Fin n) k)) = coheight p + 1 := by
  apply le_antisymm _ (coheight_add_one_le h.lt)
  rw [← WithBot.coe_le_coe, coheight_bot_eq_krullDim, ← ringKrullDim,
    WithBot.coe_add, p.coe_coheight, WithBot.coe_one]
  obtain ⟨M, hm, hp⟩ := Ideal.exists_le_maximal p.asIdeal Ideal.IsPrime.ne_top'
  obtain ⟨a, ha⟩ := principal_of_covBy p h
  rw [ha] at hp ⊢
  simpa [height_maxPoly] using Ideal.height_le_ringKrullDim_quotient_add_one
    (hp (Ideal.subset_span (Set.mem_singleton a)))


private lemma OAI.NumberTheory.Langlands.covBy_base [Algebra k R] [IsDomain R]
    (h : Algebra.FiniteExpansion k R) {p : PrimeSpectrum R} (hp : ⊥ ⋖ p) :
    coheight (⊥ : PrimeSpectrum R) = coheight p + 1 := by
  obtain ⟨n, f, hf, hi⟩ := h.normalization
  let A := MvPolynomial (Fin n) k
  let := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral A R := ⟨hi⟩
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  have e : PrimeSpectrum.comap f.toRingHom ⊥ = ⊥ :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective f hf)
  rw [← hi.coheight_comap, ← hi.coheight_comap p, e]
  apply coheight_poly
  constructor
  · simpa only [e] using hi.strictMono_comap hp.lt
  · intro q hq hqp
    -- An intermediate prime lifts by going down.
    obtain ⟨I, hI, hI', he⟩ := Ideal.exists_ideal_lt_liesOver_of_lt p.asIdeal
      (show q.asIdeal < p.asIdeal.under A from hqp)
    let z : PrimeSpectrum R := ⟨I, hI'⟩
    refine hp.2 (show ⊥ < z from bot_lt_iff_ne_bot.mpr ?_) (show z < p from hI)
    intro hz
    have e' : q = PrimeSpectrum.comap f.toRingHom z :=
      PrimeSpectrum.ext he.1
    exact hq.ne (by rw [e', hz, e])


/-- Coheight drops by exactly one at any immediate specialization. -/
lemma OAI.NumberTheory.Langlands.Algebra.FiniteExpansion.coheight_of_covBy [Algebra k R]
    (h : Algebra.FiniteExpansion k R) {p q : PrimeSpectrum R} (hp : p ⋖ q) :
    coheight p = coheight q + 1 := by
  let A := R ⧸ p.asIdeal
  let f := algebraMap R A
  have hi : f.IsIntegral := RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral R A := ⟨hi⟩
  have e : PrimeSpectrum.comap f ⊥ = p := PrimeSpectrum.ext Ideal.mk_ker
  obtain ⟨z, ez⟩ : ∃ z, PrimeSpectrum.comap f z = q := by
    have hle : PrimeSpectrum.comap f ⊥ ≤ q := e.le.trans hp.lt.le
    obtain ⟨I, _, hI, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
      (⊥ : Ideal A) hle
    exact ⟨⟨I, hI⟩, PrimeSpectrum.ext he⟩
  have hc : ⊥ ⋖ z := by
    constructor
    · exact bot_lt_iff_ne_bot.mpr fun hz => hp.lt.ne (by rw [← ez, hz, e])
    · intro y hy hz
      apply hp.2
      · rw [← e]
        exact hi.strictMono_comap hy
      · rw [← ez]
        exact hi.strictMono_comap hz
  have h1 := hi.coheight_comap ⊥
  rw [e] at h1
  rw [h1, ← ez, hi.coheight_comap]
  exact covBy_base (h.quotient p.asIdeal) hc
