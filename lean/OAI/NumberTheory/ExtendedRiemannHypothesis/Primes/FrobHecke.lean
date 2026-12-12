module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke

/-!
# Analytic continuation for the Frobenius prime weights
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Finset Filter Module
open scoped Classical

/-- For all `g`, the prime Dirichlet series `D_g` has a simple-pole
meromorphic continuation to `Re s > 1/2`, with the only pole on
`Re s ≥ 1` at 1, of residue `1/[K:ℚ]`. -/
public theorem frobAnalytic (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] :
    FrobAnalytic K := by
  intro g
  have := classFieldTheory
  obtain ⟨L, hL, I, hI, χ, c, hmain, hexp⟩ := frobExpansion g
  let a := (finrank ℚ K : ℂ)⁻¹
  have h := (HasResidues.sum (t := univ)
    (fun i _ => (hecke_hasResidues (χ i)).mul (c i))).mul a
  refine ⟨_, h.congr_cofinite ?_, ?_, primeWeight_nonneg g, primeWeight_le g⟩
  · filter_upwards [hexp] with p hp
    simp only [primeWeight, Complex.ofReal_mul, ← mul_assoc, ← sum_mul, hp]
    have hd : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    rw [inv_mul_cancel₀ hd, one_mul]
  · intro s hs
    simp only [hecke_residue _ hs.ge]
    by_cases he : s = 1
    · simp [he, a, hmain]
    · simp [he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
