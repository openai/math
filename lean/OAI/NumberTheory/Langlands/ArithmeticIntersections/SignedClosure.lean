module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGrowth

/-!
# Scalar spectrum closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory
open scoped ENNReal

theorem signedTheory : SignedTheory := by
  constructor
  · intro S hS hp
    rcases hp with hall|hs
    · have h0 : (0 : ℝ) < 1/2 := by norm_num
      have ha (v : ℝ) (hv : 0 < v) : ∃ μ D, PackedRep S 1 1 (1/2) v μ D :=
        ((hall v hv).mixed.tent (hall v hv) hS hv).packedRep h0 hv
      obtain ⟨_,_,h⟩ := ha 1 zero_lt_one
      exact ⟨_, h.scalar hS h0 zero_lt_one (h.division h0 zero_lt_one (.inr ha))⟩
    · obtain ⟨u,hu,hp⟩ := hs
      obtain ⟨_,_,h⟩ := (hp.mixed.tent hp hS hu).packedRep zero_lt_one hu
      exact ⟨_, h.scalar hS zero_lt_one hu (h.division_large (by norm_num) hu (by simp))⟩
  · intro S a b u hS hb hu hp hm
    obtain ⟨μ,D,h⟩ := (hm.tent hp hS hu).packedRep zero_lt_one hu
    have := h.temperate
    have hk := h.division_large (by norm_num) hu hb
    refine ⟨μ,D,h.nonneg,hk,hk.poly_growth ⟨D,fun t => ?_⟩⟩
    rw [quadDensity, abs_mul, abs_of_nonneg h.nonneg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs t, abs_nonneg t]) h.nonneg

/-- P1 scalar:spectrum. See `ScalarEnergy` and `ScalarSpectrum`. -/
theorem ScalarEnergy.spectrum {S : Set Nat.Primes} {E : (ℝ → ℝ) → ℝ≥0∞}
    (hE : ScalarEnergy S E) (hs : IsSparse S)
    (he : ∀ u, 0 < u → E (pulse (1 / 2) u) ≠ ∞) :
    ∃ M : Measure ℝ, ScalarSpectrum S M :=
  letI := signedTheory
  hE.spectrum_of_signed hs he

end OAI.NumberTheory.Langlands.ArithmeticIntersections
