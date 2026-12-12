module

public import OAI.NumberTheory.ABC.Witt.Vec
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.WittVector.Compare
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.Exponential.Probe.Primes

namespace OAI.NumberTheory.ABC.Witt

open Filter

/-- Arbitrarily large primes where a given number field embeds in ℚₚ. -/
lemma frequently_embeds (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (K →+* ℚ_[p]) := by
  have hw := OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep K 0
  -- Demand log p beyond those in any fixed finite set.
  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨s, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, (good p hp).2, rfl⟩)))

/-- A ring finitely generated over ℤ and of characteristic zero admits
maps to the truncated Witt ring of 𝔽ₚ for arbitrarily large primes. -/
public lemma frequently_witt (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] [CharZero R] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (R →+* W p s (ZMod p)) := by
  obtain ⟨K, _, h⟩ := OAI.NumberTheory.Transcendence.exists_padic_specialization R
  apply OAI.NumberTheory.Transcendence.primes_tendsto.frequently
  refine ((frequently_embeds K).and_eventually h).mono ?_
  rintro p ⟨⟨ψ⟩, hp⟩
  obtain ⟨φ⟩ := hp ψ
  exact ⟨inferInstance, ⟨W.ofFull.comp ((WittVector.fromPadicInt _).comp φ)⟩⟩

end OAI.NumberTheory.ABC.Witt
