module

public import OAI.RingTheory.LogValuation.Basic
import OAI.RingTheory.LogValuation.Extension

/-!
# A valuative criterion for spanning by products

Abstract core of the span lemma for the effective abc paper.
If the nonempty words in generators do not span 1 over the generic
base, there is a separating log valuation. Instead of passing
to fractions in the hypothesis, we work directly with polynomial
relations. Instead of a DVR we use an arbitrary valuation
centered at zero in formal generator space (the prime cut out by
the variables), via the seed valuation API.

Once we have a relation, we also pack word lengths into a short
window as needed for Frobenius extraction later on.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory MvPolynomial

universe u
variable (B : Type*) [CommRing B]
variable {R : Type u} [CommRing R] [Algebra B R] (G : Set R)

/-- Span of words in a length window. -/
private def window (a b : ℕ) : Submodule B R :=
  Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
    a ≤ l.length ∧ l.length ≤ b ∧ x = l.prod}

variable {B G}

private lemma word_mem {a b : ℕ} (l : List R) (hl : ∀ y ∈ l, y ∈ G)
    (ha : a ≤ l.length) (hb : l.length ≤ b) :
    l.prod ∈ window B G a b :=
  Submodule.subset_span ⟨l, hl, ha, hb, rfl⟩

private lemma enlarge {a b c : ℕ} (h : b ≤ c) :
    window B G a b ≤ window B G a c :=
  Submodule.span_mono fun _ ⟨l, hl, ha, hb, e⟩ => ⟨l, hl, ha, hb.trans h, e⟩

private lemma mul_mem_of_word {a b : ℕ} {x y : R} {M : Submodule B R}
    (hx : x ∈ window B G a b)
    (h : ∀ l : List R, (∀ z ∈ l, z ∈ G) → a ≤ l.length → l.length ≤ b →
      l.prod * y ∈ M) :
    x * y ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, ha, hb, rfl⟩ := hx; exact h l hl ha hb
  | zero => simp
  | add _ _ _ _ hx hx' => rw [add_mul]; exact M.add_mem hx hx'
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact M.smul_mem _ hx

/-- Evaluating any polynomial minus its constant gives a combination
of nonempty words; lengths are bounded if we fix this polynomial. -/
private lemma eval_mem (f : MvPolynomial G B) :
    ∃ d : ℕ, aeval ((↑) : G → R) f - algebraMap B R (constantCoeff f) ∈ window B G 1 d := by
  induction f using MvPolynomial.induction_on with
  | C => exact ⟨0, by simp⟩
  | add _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    use max a b
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem (enlarge (le_max_left _ _) ha) (enlarge (le_max_right _ _) hb)
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    use a + 1
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero,
      aeval_X, ← sub_add_cancel (aeval _ f) (algebraMap B R (constantCoeff f)), add_mul]
    apply add_mem
    · apply mul_mem_of_word ha
      intro l hl _ h
      rw [mul_comm, ← List.prod_cons]
      apply word_mem
      · simpa only [List.forall_mem_cons] using And.intro i.property hl
      · simp
      · simpa using h
    · rw [← Algebra.smul_def]
      apply Submodule.smul_mem
      rw [show (i : R) = [(i : R)].prod from List.prod_singleton.symm]
      exact word_mem _ (by simp) (by simp) (by simp)

/-- Iteratively pad the shortest words by expanding one more copy
of the scalar on them. -/
private lemma pack {h : B} {d : ℕ} (hh : algebraMap B R h ∈ window B G 1 d) (a : ℕ) :
    algebraMap B R (h ^ a) ∈ window B G a (a + d) := by
  induction a with
  | zero =>
    rw [pow_zero, map_one]
    exact word_mem [] (by simp) (by simp) (by simp)
  | succ a ih =>
    rw [pow_succ, map_mul]
    apply mul_mem_of_word ih
    intro l hl ha hb
    rw [mul_comm]
    rcases ha.eq_or_lt with e|h'
    · apply mul_mem_of_word hh
      intro l' hl' ha' hb'
      rw [← List.prod_append]
      exact word_mem _ (List.forall_mem_append.mpr ⟨hl', hl⟩)
        (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (word_mem _ hl h' (by omega))

variable (B G) [IsDomain B] [IsDomain R]
variable (hit : ∀ {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation R Γ), (∀ b : B, b ≠ 0 → v (algebraMap B R b) = 0) → ∃ x ∈ G, 0 ≤ v x)
include hit

/-- If every valuation trivial on the base hits some generator at nonnegative
log value, there is a polynomial relation with nonzero constant coefficient. -/
private lemma relation :
    ∃ f : MvPolynomial G B, aeval ((↑) : G → R) f = 0 ∧ constantCoeff f ≠ 0 := by
  by_contra! fail
  let i := algebraMap R (FractionRing R)
  let j : MvPolynomial G B →+* FractionRing R := i.comp (aeval ((↑) : G → R)).toRingHom
  have ker : RingHom.ker j ≤ RingHom.ker constantCoeff := by
    intro f hf
    apply fail
    exact IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact hf)
  have := RingHom.ker_isPrime (constantCoeff (R := B) (σ := G))
  obtain ⟨S, hS, hP⟩ := LogValuation.exists_subring_with_center _ _ ker
  let v := (LogValuation.ofSubring S).comap i
  have neg (f : MvPolynomial G B) :
      v (aeval ((↑) : G → R) f) < 0 ↔ constantCoeff f = 0 :=
    (LogValuation.ofSubring_lt_zero_iff S (j f)).trans (hP f)
  have trivial (b : B) (hb : b ≠ 0) : v (algebraMap B R b) = 0 := by
    rw [← aeval_C ((↑) : G → R)]
    refine le_antisymm ((LogValuation.ofSubring_le_zero_iff S _).mpr (hS (C b))) ?_
    rwa [← not_lt, neg, constantCoeff_C]
  obtain ⟨x, hx, hx'⟩ := hit v trivial
  apply hx'.not_gt
  simpa only [aeval_X] using (neg (X ⟨x, hx⟩)).mpr (constantCoeff_X _ _)

/-- If every valuation trivial on the base hits some generator at nonnegative
log value, then sufficiently long words span 1 over the generic base (after clearing
denominators). Here we choose lengths in a narrow window starting at a power. -/
public theorem packed_of_hit {p : ℕ} (hp : 1 < p) (S : ℕ) :
    ∃ (n : ℕ) (h : B), h ≠ 0 ∧
      algebraMap B R h ∈ Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
        p ^ n ≤ l.length ∧ S * l.length ≤ (S + 1) * p ^ n ∧ x = l.prod} := by
  obtain ⟨f, hf, hne⟩ := relation B G hit
  obtain ⟨d, hd⟩ := eval_mem f
  rw [hf, zero_sub, neg_mem_iff] at hd
  let n := S * d
  have bound : S * d ≤ p ^ n := (Nat.lt_pow_self hp).le
  refine ⟨n, constantCoeff f ^ (p ^ n), pow_ne_zero _ hne, ?_⟩
  refine Submodule.span_mono ?_ (pack hd (p ^ n))
  rintro x ⟨l, hl, hlo, hhi, rfl⟩
  refine ⟨l, hl, hlo, (Nat.mul_le_mul_left S hhi).trans ?_, rfl⟩
  rw [mul_add, add_mul, one_mul]
  gcongr

end OAI.NumberTheory.ABC.Effective.Line.Span
