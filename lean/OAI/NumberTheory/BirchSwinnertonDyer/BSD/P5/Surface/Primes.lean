module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Small primes and class number for the cubic example. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open IsDedekindDomain NumberField Module

/-- Information about primes over 2 and 7: residue sizes and valuations. -/
structure BadPrimes {L : Type} [Field L] [NumberField L] [Places L] (b : L) (q : ℕ) : Prop where
  dyadic : ∃! v : FPlace L, (v.p : ℕ) = 2
  uniform (v : FPlace L) : (v.p : ℕ) = 2 → v.toPrime.valuation L (b - 1) = WithZero.exp (-1)
  other (v : FPlace L) : (v.p : ℕ) ≠ 2 → v.toPrime.valuation L (b - 1) = 1
  unit (v : FPlace L) : v.toPrime.valuation L b = 1
  seven (n : ℕ) : n = 2 ∨ n = 3 → ∃ v : FPlace L, (v.p : ℕ) = 7 ∧ v.q = q ∧
    v.toPrime.valuation L (7 : L) = WithZero.exp (-1) ∧ v.toPrime.valuation L (b - n) < 1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

namespace Fields

section
variable [Places K]

private lemma card (v : FPlace K) : v.q = Nat.card (𝓞 K ⧸ v.asIdeal) := v.q_eq

private lemma prime_divides (v : FPlace K) : (v.p : ℕ) ∣ v.q := by
  let := v.charP_quotient
  rw [card, ← CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal)]
  rw [← nsmul_one]
  exact card_nsmul_eq_zero'

private lemma place (I : Ideal (𝓞 K)) (h : I.IsPrime) (hn : I ≠ ⊥) :
    ∃ v : FPlace K, v.asIdeal = I := by
  obtain ⟨v, hv⟩ := (FPlace.equivPrime (K := K)).surjective ⟨I, h, hn⟩
  exact ⟨v, congr_arg HeightOneSpectrum.asIdeal hv⟩

-- An ideal has norm the minimum possible norm for a prime factor.
private lemma principal (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0)
    (I : Ideal (𝓞 K)) (hI : I.absNorm = p ^ r)
    (min : ∀ v : FPlace K, (v.p : ℕ) = p → p ^ r ≤ v.q) :
    ∃ v : FPlace K, (v.p : ℕ) = p ∧ v.asIdeal = I := by
  have hl : 1 < I.absNorm := hI.symm ▸ one_lt_pow₀ hp.one_lt hr
  obtain ⟨J, hJ, le⟩ := I.exists_le_maximal (mt Ideal.absNorm_eq_one_iff.mpr hl.ne')
  obtain ⟨v, rfl⟩ := place J hJ.isPrime
    (ne_bot_of_le_ne_bot (mt Ideal.absNorm_eq_zero_iff.mpr (by omega : I.absNorm ≠ 0)) le)
  have dvd := Ideal.dvd_iff_le.mpr le
  have hq := map_dvd Ideal.absNorm dvd
  rw [← v.q_eq] at hq
  have hv := (Nat.prime_dvd_prime_iff_eq v.p.prop hp).mp
    (v.p.prop.dvd_of_dvd_pow (hI ▸ (prime_divides v).trans hq))
  have eq := le_antisymm (Nat.le_of_dvd (by omega) hq) (hI.symm ▸ min v hv)
  obtain ⟨A, rfl⟩ := dvd
  rw [map_mul, ← v.q_eq] at eq
  have h : A = ⊤ := Ideal.absNorm_eq_one_iff.mp
    (mul_left_cancel₀ v.q_pos.ne' (by rw [mul_one, ← eq]))
  exact ⟨v, hv, by rw [h, ← Ideal.one_eq_top, mul_one]⟩

lemma uniform (v : FPlace K) (x : 𝓞 K) (h : v.asIdeal = Ideal.span {x}) :
    v.toPrime.valuation K x = WithZero.exp (-1) := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact v.toPrime.ne_bot (by simpa using h)
  change v.toPrime.valuation K (algebraMap _ _ _) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hx,
    ← h, Associates.count_self]
  · rw [Nat.cast_one]
  · exact Associates.irreducible_mk.mpr v.toPrime.prime.irreducible

private lemma val_one (v : FPlace K) (x : 𝓞 K) (h : Ideal.Quotient.mk v.asIdeal x ≠ 0) :
    v.toPrime.valuation K x = 1 :=
  (HeightOneSpectrum.valuation_eq_one_iff_notMem ..).mpr (mt Ideal.Quotient.eq_zero_iff_mem.mpr h)

end

section
variable [Places M] (s : BaseField K)

-- Minimal prime norms predicted by inertness (above 2, 7).
-- The use cases here are M = K, or M from the cubic construction.
private def Lower (K M : Type) [Field K] [Field M] [Algebra K M]
    [NumberField M] [Places M] : Prop :=
  ∀ p : ℕ, p = 2 ∨ p = 7 → ∀ v : FPlace M, (v.p : ℕ) = p → p ^ Module.finrank K M ≤ v.q

private abbrev β := algebraMap (𝓞 K) (𝓞 M) s.integer

omit [Places M] in
private lemma βeq : (β (M := M) s) ^ 2 = 1 - 2 * β s := by
  apply Subtype.ext
  change (algebraMap K M s.b) ^ 2 = 1 - 2 * algebraMap K M s.b
  simpa [map_ofNat] using congr_arg (algebraMap K M) s.eqn

private lemma βdyadic (v : FPlace M) :
    Ideal.Quotient.mk v.asIdeal (β s - 1) = 0 ↔ (v.p : ℕ) = 2 := by
  let := v.charP_quotient
  have h : (β (M := M) s - 1) ^ 2 = 2 * β s ^ 2 := by
    linear_combination -βeq (M := M) s
  have u : IsUnit (β (M := M) s ^ 2) := (s.unit.map _).pow _
  rw [← sq_eq_zero_iff, ← map_pow, h, map_mul, mul_eq_zero, or_iff_left (u.map _).ne_zero,
    map_ofNat, ← Nat.cast_ofNat, CharP.cast_eq_zero_iff _ v.p,
    Nat.prime_dvd_prime_iff_eq v.p.prop Nat.prime_two]

private lemma dyadic (low : Lower K M) :
    (∃! v : FPlace M, (v.p : ℕ) = 2) ∧
      ∀ v : FPlace M, (v.p : ℕ) = 2 → v.asIdeal = Ideal.span {β s - 1} := by
  have h := abs_linear s M 1
  rw [Int.cast_one] at h
  obtain ⟨v, hv, gen⟩ := principal _ _ Nat.prime_two finrank_pos.ne' _ h (low _ (.inl rfl))
  have eq (w : FPlace M) (hw : (w.p : ℕ) = 2) : v.asIdeal = w.asIdeal := by
    refine v.toPrime.isMaximal.eq_of_le w.toPrime.isPrime.ne_top ?_
    change v.asIdeal ≤ _
    rw [gen]
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (Ideal.Quotient.eq_zero_iff_mem.mp
      ((βdyadic s w).mpr hw))
  exact ⟨⟨v, hv, fun w hw => FPlace.equivPrime.injective
    (HeightOneSpectrum.ext (eq w hw).symm)⟩, fun w hw => (eq w hw).symm.trans gen⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Construct primes at 7. b−2, b+4 have norm 7 or 343 and
-- the conjugate is a unit at the corresponding prime.
private lemma seven (low : Lower K M) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    ∃ v : FPlace M, (v.p : ℕ) = 7 ∧ v.q = 7 ^ Module.finrank K M ∧
      v.toPrime.valuation M (7 : M) = WithZero.exp (-1) ∧
      v.toPrime.valuation M (algebraMap K M s.b - n) < 1 := by
  obtain ⟨i, hi, hj, hne⟩ : ∃ i : ℤ, i ^ 2 + 2 * i - 1 = 7 ∧
      (i : ZMod 7) = n ∧ -2 - (i : ZMod 7) - i ≠ 0 := by
    rcases hn with rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨-4, by decide⟩
  have h := abs_linear s M i
  rw [hi] at h
  obtain ⟨v, hv, gen⟩ := principal 7 _ (by decide) finrank_pos.ne' _ h (low _ (.inr rfl))
  refine ⟨v, hv, by rw [v.q_eq, gen]; exact h, ?_⟩
  let φ := Ideal.Quotient.mk v.asIdeal
  have e : φ (β s) = i := by
    have h0 : φ (β (M := M) s - i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [gen]; exact Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_intCast, sub_eq_zero] at h0
  let := v.charP_quotient
  let f := ZMod.castHom (show (v.p : ℕ) ∣ 7 from hv ▸ dvd_refl _) (𝓞 M ⧸ v.asIdeal)
  let b := algebraMap K M s.b
  constructor
  · have u : v.toPrime.valuation M (b - i) = WithZero.exp (-1) := uniform v _ gen
    have u' := val_one v (-2 - β (M := M) s - i) (by
      change φ _ ≠ 0
      rw [map_sub, map_sub, map_neg, map_ofNat, map_intCast, e]
      simpa only [map_sub, map_neg, map_ofNat, map_intCast, map_zero] using f.injective.ne hne)
    have hb : b ^ 2 = 1 - 2 * b := by
      unfold b; simpa [map_ofNat] using congr_arg (algebraMap K M) s.eqn
    have h7 : (i : M) ^ 2 + 2 * i - 1 = 7 := by exact_mod_cast hi
    have q : (b - i) * (-2 - b - i) = 7 := by linear_combination h7 - hb
    rw [← q, map_mul, u]
    exact (congr_arg _ u').trans (mul_one _)
  · exact (v.toPrime.valuation_lt_one_iff_mem (β (M := M) s - n)).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp (by
        change φ _ = 0
        rw [map_sub, map_natCast, e, sub_eq_zero]
        simpa using congr_arg f hj))

private lemma bad (low : Lower K M) :
    BadPrimes (algebraMap K M s.b) (7 ^ Module.finrank K M) where
  dyadic := (dyadic s low).1
  uniform v h := uniform v _ ((dyadic s low).2 v h)
  other v h := val_one v _ (mt (βdyadic s v).mp h)
  unit v := val_one v (β s) (((s.unit.map _).map _).ne_zero)
  seven := seven s low

open Polynomial

-- A residue field size lower bound when g has a root
private lemma bound {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    (φ : ZMod p →+* R) (g : (ZMod p)[X]) (hg : Irreducible g) (x : R)
    (hx : eval₂ φ x g = 0) : p ^ g.natDegree ≤ Nat.card R := by
  let : Fact (Irreducible g) := ⟨hg⟩
  let b := AdjoinRoot.powerBasis hg.ne_zero
  let f := AdjoinRoot.lift φ x hx
  have := Module.Finite.of_basis b.basis
  have h := Nat.card_le_card_of_injective f f.injective
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), b.finrank,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

private lemma cubic_seven (b : ZMod 7) (hb : b = 2 ∨ b = -4) :
    Irreducible (cubic b) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [cubic_degree]; decide) ?_
  intro x
  rw [IsRoot, eval, cubic_eval, RingHom.id_apply]
  rcases hb with rfl | rfl <;> fin_cases x <;> decide

-- Reducing the cubic at v, then applying this lower bound
private lemma lower (t : Intersection s M) : Lower K M := by
  intro p hp v hv
  rw [t.degree, card]
  let R := 𝓞 M ⧸ v.asIdeal
  have : Finite R := Nat.finite_of_card_ne_zero ((card v) ▸ v.q_pos.ne')
  let φ := Ideal.Quotient.mk v.asIdeal
  let := v.charP_quotient
  let f : ZMod p →+* R := ZMod.castHom (dvd_of_eq hv) _
  let α : 𝓞 M := ⟨t.α, t.integral_α⟩
  let b := β (M := M) s
  have : ∃ z : ZMod p, f z = φ b ∧ Irreducible (cubic z) := by
    rcases hp with rfl | rfl
    · exact ⟨1, by rw [map_one]; symm; apply sub_eq_zero.mp
                   rw [← map_one φ, ← map_sub]; exact (βdyadic s v).mpr hv, cubic_two⟩
    · have h7 : (7 : R) = 0 := by
        simpa [map_ofNat] using congr_arg f (by decide : (7 : ZMod 7) = 0)
      have h : (b - 2) * (b + 4) = -7 := by
        unfold b
        linear_combination βeq (M := M) s
      apply_fun φ at h
      rw [map_mul, map_sub, map_add, map_neg, map_ofNat, map_ofNat, map_ofNat, h7, neg_zero] at h
      rcases mul_eq_zero.mp h with e | e
      · exact ⟨2, by rw [map_ofNat, sub_eq_zero.mp e], cubic_seven _ (.inl rfl)⟩
      · exact ⟨-4, by rw [map_neg, map_ofNat, eq_neg_of_add_eq_zero_left e],
          cubic_seven _ (.inr rfl)⟩
  have hp' : Fact p.Prime := ⟨hv ▸ v.p.prop⟩
  obtain ⟨z, ze, hz⟩ := this
  rw [← cubic_degree z]
  refine bound f _ hz (φ α) ?_
  rw [cubic_eval, ze, sub_eq_zero]
  have e : α * (α - 1) * (α - b) = b ^ 4 := Subtype.ext t.eqn
  simpa using congr_arg φ e

-- Similarly the sqrt(2) polynomial over 3 and 5
include s in
private lemma odd (v : FPlace M) {p : ℕ} (hp : p = 3 ∨ p = 5) (hv : (v.p : ℕ) = p) :
    p ^ 2 ≤ v.q := by
  let g : (ZMod p)[X] := X ^ 2 - C 2
  have : Fact p.Prime := ⟨hv ▸ v.p.prop⟩
  have hd : g.natDegree = 2 := by unfold g; compute_degree!
  have hnot : ∀ x : ZMod p, x ^ 2 - 2 ≠ 0 := by
    clear hd g
    rcases hp with rfl | rfl <;> decide +revert
  have hg : Irreducible g := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_
    intro x
    simpa [IsRoot, g] using hnot x
  let φ := Ideal.Quotient.mk v.asIdeal
  let := v.charP_quotient
  let f : ZMod p →+* _ := ZMod.castHom (dvd_of_eq hv) (𝓞 M ⧸ v.asIdeal)
  rw [card, ← hd]
  have : Finite (𝓞 M ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero ((card v) ▸ v.q_pos.ne')
  refine bound f g hg (φ (β s + 1)) ?_
  have h : (β (M := M) s + 1) ^ 2 - 2 = 0 := by linear_combination βeq (M := M) s
  rw [← eval_map]
  simpa [g, map_ofNat] using congr_arg φ h

-- In M, any nonzero prime with norm ≤ 8 is dyadic, hence principal
private lemma small (t : Intersection s M) (I : Ideal (𝓞 M)) (hi : I.IsPrime) (hn : I ≠ ⊥)
    (h : I.absNorm ≤ 8) : I.IsPrincipal := by
  obtain ⟨v, rfl⟩ := place I hi hn
  rw [← v.q_eq] at h
  have hlow := lower s t
  have hp : (v.p : ℕ) = 2 := by
    have hp := (Nat.le_of_dvd v.q_pos (prime_divides v)).trans h
    generalize e : (v.p : ℕ) = p at *
    have hv := e ▸ v.p.prop
    interval_cases p <;> try contradiction
    · rfl
    · have := odd s v (.inl rfl) e
      omega
    · have := odd s v (.inr rfl) e
      omega
    · have := hlow 7 (.inr rfl) v e
      rw [t.degree] at this
      omega
  exact ⟨_, (dyadic s hlow).2 v hp⟩

end

end Fields

lemma BaseField.primes [Places K] (s : BaseField K) : BadPrimes s.b 7 := by
  have low : Fields.Lower K K := by
    intro p _ v hv
    rw [Module.finrank_self, pow_one, ← hv]
    exact Nat.le_of_dvd v.q_pos (Fields.prime_divides v)
  simpa using Fields.bad s low

lemma Intersection.primes [Places M] {s : BaseField K} (t : Intersection s M) :
    BadPrimes (algebraMap K M s.b) 343 := by
  have := Fields.bad s (Fields.lower s t)
  rw [t.degree] at this
  exact this

lemma BaseField.pid (s : BaseField K) : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [s.discr_value, s.signature.2, s.degree]
  norm_num [Nat.factorial]

lemma Intersection.pid [Places M] {s : BaseField K} (t : Intersection s M) :
    IsPrincipalIdealRing (𝓞 M) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi h
  refine Fields.small s t I hi (nonZeroDivisors.ne_zero I.2) (Nat.le_of_lt_succ ?_)
  rw [t.absolute_degree, t.discr_value, t.signature.2] at h
  rw [← Nat.cast_lt (α := ℝ)]
  refine lt_of_le_of_lt h ?_
  norm_num [Nat.factorial]
  have hs : Real.sqrt 187904 < 434 := by rw [Real.sqrt_lt'] <;> norm_num
  calc
    _ < 4 / 3 * (5 / 324 * (434 : ℝ)) := by
      gcongr
      exact Real.pi_gt_three
    _ < _ := by norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
