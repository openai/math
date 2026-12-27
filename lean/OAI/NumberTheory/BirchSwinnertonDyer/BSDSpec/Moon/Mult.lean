module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS

/-!
# Tate multiplicities, switching conventions

Conventions:
* V cohomological: `tateDim` twists by cyclotomic to the +j.
* Homological dual: Transfer's `tate` twists by cyclotomic to −j.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open Abelian Trace Trace.Transfer

variable {K : Type} [Field K] (V : Rho (Galois K))
  (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

public lemma untwistDual (j : ℕ) :
    (untwist ℓ V.dual.ss j).invDim = tateDim V ℓ j := by
  rw [untwist, (V.ss_dual.twist _).invDim_eq, ← Rho.dual_twist,
    (V.semisimple_ss.twist _).invDim_dual, tateDim, (V.ss_twist _).invDim_eq]

private lemma active_nat (j : ℕ) : Active j := by simp [Active]

public lemma tateDual (j : ℕ) :
    Transfer.tate ℓ j V.dual.ss = tateDim V ℓ j := by
  rw [Transfer.tate, _root_.ite_eq_left (active_nat j), m, _root_.ite_eq_left (active_nat j), Nat.floor_natCast, untwistDual]

public lemma active_half {w : ℕ} (h : Active ((w : ℝ) / 2)) :
    Even w ∧ (m ((w : ℝ)/2) : ℝ) = (w : ℝ) / 2 := by
  rw [m, _root_.ite_eq_left h]
  set n := ⌊(w : ℝ) / 2⌋₊
  change (w : ℝ)/2 - 1/2 < n at h
  have h' : (n : ℝ) ≤ (w : ℝ)/2 := Nat.floor_le (by positivity)
  have e : w = n+n := by
    refine Nat.le_antisymm (Nat.lt_succ_iff.mp ?_) ?_ <;> rify <;> linarith
  exact ⟨⟨n, e⟩, by rw [e]; push_cast; ring⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
