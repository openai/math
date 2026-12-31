module

public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Finite places over a rational prime

This small file gives a bound for the sum of residue degrees, by norms (enough
for L-function theory). No dependence on general place extension theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

open _root_.NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-- Residue degree over the rational prime. -/
def resDeg : ℕ := v.q.factorization v.p.val

lemma prod_q_dvd {l : Nat.Primes} {s : Finset (FinPlace K)}
    (h : ∀ w ∈ s, w.p = l) :
    ∏ w ∈ s, w.q ∣ l.val ^ Module.finrank ℚ K := by
  unfold q
  rw [← map_prod, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
  apply Ideal.absNorm_dvd_absNorm_of_le
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (fun a _ b _ hab ↦ HeightOneSpectrum.isCoprime_of_ne a b hab)]
  exact le_iInf₂ fun w hw ↦ (Ideal.span_singleton_le_iff_mem _).mpr (h w hw ▸ p_mem w)

lemma q_dvd : v.q ∣ v.p.val ^ Module.finrank ℚ K := by
  simpa using prod_q_dvd (l := v.p) (s := {v}) (by simp)

lemma q_eq : v.q = v.p.val ^ v.resDeg := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow v.p.property).mp v.q_dvd
  rw [resDeg, hk, v.p.property.factorization_pow, Finsupp.single_eq_same]

lemma resDeg_pos : 0 < v.resDeg := by
  by_contra! hv
  exact v.one_lt_q.ne' (v.q_eq.trans (by rw [Nat.eq_zero_of_le_zero hv, pow_zero]))

lemma p_le_q : v.p.val ≤ v.q := by
  rw [v.q_eq]
  exact Nat.le_self_pow (by have := v.resDeg_pos; omega) _

lemma q_le_pow : v.q ≤ v.p.val ^ Module.finrank ℚ K :=
  Nat.le_of_dvd (pow_pos v.p.property.pos _) v.q_dvd

variable (K)

lemma finite_over (l : Nat.Primes) : Set.Finite {w : FinPlace K | w.p = l} :=
  (finite_q_le (l.val ^ Module.finrank ℚ K)).subset (fun w hw ↦ (show w.p = l from hw) ▸ w.q_le_pow)

/-- Places over a rational prime. -/
def placesOver (l : Nat.Primes) : Finset (FinPlace K) := (finite_over K l).toFinset

variable {K}

@[simp] lemma mem_placesOver (l : Nat.Primes) : v ∈ placesOver K l ↔ v.p = l := by
  simp [placesOver]

variable (K)

lemma sum_resDeg_le (l : Nat.Primes) :
    ∑ w ∈ placesOver K l, w.resDeg ≤ Module.finrank ℚ K := by
  rw [← Nat.pow_dvd_pow_iff_le_right l.property.one_lt, ← Finset.prod_pow_eq_pow_sum]
  have h : ∀ w ∈ placesOver K l, w.p = l := fun w ↦ (mem_placesOver w l).mp
  have h' : ∀ w ∈ placesOver K l, l.val ^ w.resDeg = w.q := by
    intro w hw
    rw [w.q_eq, h w hw]
  rw [Finset.prod_congr rfl h']
  exact prod_q_dvd h

lemma card_placesOver_le (l : Nat.Primes) : (placesOver K l).card ≤ Module.finrank ℚ K := by
  refine le_trans ?_ (sum_resDeg_le K l)
  simpa using Finset.sum_le_sum (s := placesOver K l) (f := fun _ ↦ 1) (g := resDeg)
    (fun w _ ↦ w.resDeg_pos)

end OAI.NumberTheory.Langlands.FinPlace
