module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.D.Collision
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

private lemma bad_le {e : ℤ} (he : e ≠ 0) {A : ℝ} (he' : |(e : ℝ)| ≤ exp A) :
    (e.natAbs.primeFactors.card : ℝ) ≤ 2 * A := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr he) (Nat.prod_primeFactors_dvd e.natAbs)
  have h' := e.natAbs.primeFactors.pow_card_le_prod (fun p ↦ p) 2
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
  scl only [he', h'.trans h]

/-- Supply at least `n` primes with log in `[L, 6L]`. -/
public theorem helper_primes {n : ℕ} {e : ℤ} {A L : ℝ} (hL : 10 ≤ L) (he : e ≠ 0)
    (he' : |(e : ℝ)| ≤ exp A)
    (h : n + 2 * A ≤ exp L) :
    ∃ f : Fin n → ℕ, Injective f ∧
      ∀ i, (f i).Prime ∧ (¬ (f i : ℤ) ∣ e) ∧ L ≤ log (f i) ∧ log (f i) ≤ 6 * L := by
  let u := ⌈exp L⌉₊
  have hu : 100 ≤ u := by scl unfold [u] only [hL]
  obtain ⟨q, hq, hq', hlo, hhi⟩ := OAI.NumberTheory.Transcendence.MumfordTate.D.exists_primes u hu
  let P := univ.map (Embedding.mk q hq)
  let bad := e.natAbs.primeFactors
  let good := P \ bad
  have hc : n + bad.card ≤ P.card := by
    simp only [P, card_map, card_univ, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    exact ((add_le_add le_rfl (bad_le he he')).trans h).trans (Nat.le_ceil _)
  obtain ⟨f⟩ : Nonempty (Fin n ↪ good) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.le_of_add_le_add_right (hc.trans (card_le_card_sdiff_add_card))
  refine ⟨Subtype.val ∘ f, Subtype.val_injective.comp f.injective, ?_⟩
  intro i
  dsimp only [comp_apply]
  obtain ⟨hm, hn⟩ := mem_sdiff.mp (f i).property
  obtain ⟨j, _, heq⟩ := mem_map.mp hm
  change q j = _ at heq
  rw [← heq] at hn ⊢
  have hp : (0 : ℝ) < q j := by exact_mod_cast (hq' j).pos
  refine ⟨hq' j, fun hd ↦ hn ((hq' j).mem_primeFactors ?_ (Int.natAbs_ne_zero.mpr he)),
    (le_log_iff_exp_le hp).mpr ?_, (log_le_iff_le_exp hp).mpr ?_⟩
  · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hlo j))
  · refine (Nat.cast_le.mpr (hhi j)).trans ?_
    scl unfold [u] only [hL]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
