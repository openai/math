module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Totals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Moments.API

/-!
# Second proof for E: by moments

Using just integrality of Sha order in the final step here.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

theorem upperE (h : E.analyticRank = 2) : E.leadingCoeff.re < 1.290 := by
  exact Moments.upper E h conductorE.le

theorem via_moments :
    Nat.card E.Sha = 1 ∧ E.period * E.regulator < 1.290 := by
  have h := upperE (via_quotient.1.trans rankE)
  have nz := via_quotient.2
  rw [via_quotient.coeff, Complex.ofReal_re] at h
  rw [expand generatesE.card] at h nz
  have hc : Nat.card E.Sha = 1 := by
    have ne : Nat.card E.Sha ≠ 0 :=
      fun e => (norm_ne_zero_iff.mpr E.leadingCoeff_ne) (by simp [nz,e])
    have : (Nat.card E.Sha : ℝ) < 2 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ E.period * E.regulator by linarith [lowerE])
      exact h.trans (by linarith [lowerE])
    have : Nat.card E.Sha < 2 := by exact_mod_cast this
    omega
  exact ⟨hc, by simpa [hc] using h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
