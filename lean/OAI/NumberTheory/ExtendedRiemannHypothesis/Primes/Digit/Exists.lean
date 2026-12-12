module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Balance
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Principal
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-!
# Existence of digit primes

* Build reduction maps by contraction of ideal powers and equality of cardinalities.
* Representatives: round coordinates (we allow ties up instead of down;
  no need for rounding independence since we choose one preimage per residue).
* Use principal primes and balanced generators.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K]

private lemma exists_red (v : HeightOneSpectrum (𝓞 K))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hp : v.asIdeal.absNorm.Prime)
    (j : ℕ) :
    ∃ f : 𝓞 K →+* ZMod (v.asIdeal.absNorm ^ j), RingHom.ker f = v.asIdeal ^ j := by
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let q := v.asIdeal.absNorm
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  let I := v.asIdeal ^ j
  have : CharP (𝓞 K ⧸ I) (q ^ j) := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
      he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast
  have hc : Nat.card (𝓞 K ⧸ I) = q ^ j := map_pow Ideal.absNorm _ j
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Nat.card_eq_fintype_card] at hc
  let e := (ZMod.ringEquiv _ hc).symm
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk I),
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩

private lemma approx_int (x : K) :
    ∃ y : 𝓞 K, WidthLE (x - y) (widthCoordCost K) := by
  let f i : ℝ := (integralBasis K).repr x i
  obtain ⟨y, hy⟩ := (RingOfIntegers.basis K).equivFun.surjective (round ∘ f)
  refine ⟨y, ?_⟩
  rw [← zero_add (widthCoordCost K)]
  apply widthLE_of_coordK
  intro i
  have he : (RingOfIntegers.basis K).repr y i = round (f i) := congrFun hy i
  rw [map_sub, Finsupp.sub_apply, RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply,
    he, algebraMap_int_eq, eq_intCast, Rat.cast_sub, Rat.cast_intCast, Real.exp_zero]
  exact (abs_sub_round (f i)).trans (by norm_num)

private lemma exists_rep {n : ℕ} (f : 𝓞 K →+* ZMod n)
    (β : 𝓞 K) (hb : β ≠ 0) (hfb : f β = 0) {h : ℝ} (hw : WidthLE β h)
    (x : ZMod n) :
    ∃ y, f y = x ∧ WidthLE y (h + widthCoordCost K) := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective f x
  obtain ⟨t, ht⟩ := approx_int ((x : K) / β)
  refine ⟨x - β * t, by rw [map_sub, map_mul, hfb, zero_mul, sub_zero], ?_⟩
  have e : ((x - β * t : 𝓞 K) : K) = (β : K) * ((x : K) / β - t) := by
    rw [mul_sub, mul_div_cancel₀ _ (show (β : K) ≠ 0 by simpa using hb)]
    rfl
  apply WidthLE.of_embedding
  rw [e]
  exact (hw.map (algebraMap _ K)).mul ht

/-- There are digit primes with arbitrarily large `q`; uniformly bounded loss. -/
public theorem exists_digit_prime_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C, ∀ n, ∃ P : DigitPrime K, n < P.q ∧ P.C = C := by
  obtain ⟨B, hBpos, hB⟩ := exists_balanced_generator K
  refine ⟨B + widthCoordCost K, ?_⟩
  intro n
  obtain ⟨v, hprin, he, hp, hn⟩ := hasPrincipalPrimes K n
  let q := v.asIdeal.absNorm
  choose red hred using exists_red v he hp
  have generators (j : ℕ) :
      ∃ y, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧ ∀ σ : 𝓞 K →+* ℂ,
        Real.exp (j * digitCost K q - B) ≤ ‖σ y‖ ∧
        ‖σ y‖ ≤ Real.exp (j * digitCost K q + B) := by
    by_cases hz : j = 0
    · subst j
      exact ⟨1, by simp [hBpos.le]⟩
    simp only [hz, false_implies, true_and]
    apply hB
    · obtain ⟨x, hx⟩ := hprin
      change v.asIdeal = Ideal.span {x} at hx
      exact ⟨x ^ j, by rw [hx, Ideal.span_singleton_pow]⟩
    · rw [map_pow, Nat.cast_pow, mul_left_comm, digitCost,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
  choose β h0 hspan hbal using generators
  have hb (j) : β j ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, hspan]
    exact pow_ne_zero _ v.ne_bot
  have hfb (j) : red j (β j) = 0 := by
    rw [← RingHom.mem_ker, hred, ← hspan, Ideal.mem_span_singleton]
  have hw (j) : WidthLE (β j) (j * digitCost K q + B) := fun σ => (hbal j σ).2
  choose rep hrep hwrep using fun j => exists_rep (red j) (β j) (hb j) (hfb j) (hw j)
  have hle : B ≤ B + widthCoordCost K := le_add_of_nonneg_right (widthCoordCost_pos K).le
  exact ⟨{
    q := q
    prime_q := hp
    p := v
    β := β
    β_zero := h0 0 rfl
    span_β := hspan
    red := red
    ker_red := hred
    rep := rep
    red_rep := hrep
    C := B + widthCoordCost K
    C_pos := hBpos.trans_le hle
    width_rep' j x := by rw [← add_assoc]; exact hwrep j x
    width_β' j := (hw j).mono (by gcongr)
    β_lower' j σ := le_trans (by gcongr) (hbal j σ).1
  }, hn, rfl⟩

public theorem hasDigitPrimes : HasDigitPrimes := by
  intro K _ _ n
  obtain ⟨C, hC⟩ := exists_digit_prime_uniform K
  obtain ⟨P, h, -⟩ := hC n
  exact ⟨P, h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
