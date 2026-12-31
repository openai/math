module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic

/-!
# Conjugating the coefficient function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic

open MGL _root_.MeasureTheory
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n b : ℕ}
  {U₀ : Subgroup (MGL n (Adele F))} (B : Basic F n b U₀)

lemma conj_esymm (A : Multiset ℂ) (r : ℕ) :
    conj (A.esymm r) = (A.map conj).esymm r := by
  simp [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map,
    map_multiset_prod]

def mate : Basic F n b U₀ where
  Φ d := conj (B.Φ d)
  roots v := (B.roots v).map (·⁻¹)
  continuous := Complex.continuous_conj.comp B.continuous
  vanish := by simpa using B.vanish.star
  level _ _ h := by rw [B.level _ h]
  norm := by simpa [mul_comm] using B.norm
  card h := by simp [B.card h]
  nonzero h := by simp [B.nonzero h]
  unitary {v} h := by
    nth_rw 1 [← B.unitary h]
    simp
  hecke hv r hr d := by
    rw [← B.unitary hv]
    simpa [Satake.eigen, conj_esymm] using congrArg conj (B.hecke hv r hr d)

lemma correlation_mate (g) :
    B.mate.correlation g = conj (B.correlation g) := by
  rw [correlation, correlation, ← integral_conj]
  simp [mate]

lemma coeff_mate (Ω) : B.mate.coeff Ω = conj (B.coeff Ω) := by
  rw [coeff, coeff, ← integral_conj]
  simp_rw [correlation_mate]

lemma GoodPatch.mate' {B : Basic F n b U₀} {Ω} (h : B.GoodPatch Ω) :
    B.mate.GoodPatch Ω :=
  ⟨h.one_mem,h.isOpen,h.compact,h.frontier,by simpa [coeff_mate] using h.re⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic
