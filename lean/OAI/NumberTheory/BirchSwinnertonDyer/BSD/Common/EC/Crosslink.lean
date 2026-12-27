module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Rescue

/-!
# Comparing determinant representatives

Within a curve and branch one can cross-multiply determinant
representatives, even at different supports. This follows from
the length calculation, including the adjustments at two.

In particular primitivity in one support, one model will do.
Here we also have the input of generic independence of columns,
before interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p}
  {S T : Finset Primes} {y y' : E.cofShape → ℤ}
  {b b' : ℤ_[p]} {z z' : Γ → E.cofShape → Λ p} {c c' h h' : Λ p}
  {D D' : Screen (Λ p) (Γ × E.cofShape)}

theorem Window.cross (f : E.Window S τ y D b z c h)
    (g : E.Window T τ y' D' b' z' c' h') :
    Associated (h * (algebraMap _ (Λ p) b' * c'))
      ((algebraMap _ (Λ p) b * c) * h') := by
  rw [mul_comm _ h']
  exact Length.linked _ _ f.model g.model (Length.aligned f.kato g.kato) f.equation g.equation

/-- Transport a full-credit ledger to a test at another
window. Even when the window denominator is identically zero
this has content. -/
theorem Ledger.travels (f : E.Ledger S τ y D b z h)
    (ha : Associated (algebraMap _ (Λ p) b) h)
    (g : E.Window T τ y' D' b' z' c' h') :
    Associated (algebraMap _ (Λ p) b' * c') h' := by
  have cr := f.window.cross g
  rw [mul_one] at cr
  exact (cr.symm.of_mul_left ha (map_ne_series f.kato.ne)).symm

/-- Recover full credit at any support and in any model. -/
theorem Ledger.widens (f : E.Ledger S τ y D b z h)
    (ha : Associated (algebraMap _ (Λ p) b) h)
    (hz : E.Kato T τ y' b' z') (hd : Model T (E.gear p (wind τ)) D') :
    (∃ u, wedge (E.columns T τ y' z') u ≠ 0) ∧
      ∃ c : (Λ p)ˣ, D'.Credit (E.columns T τ y' z') (algebraMap _ (Λ p) b' * c) := by
  have early := hz.wedge_early
  refine ⟨early,?_⟩
  obtain ⟨u,hu⟩ := early
  have g := hz.window hd u
  obtain ⟨c,eq⟩ := f.travels ha g
  have ne : D'.psi u ≠ 0 := by
    intro e
    exact hu (by rw [← eq,e,mul_zero,zero_mul])
  refine ⟨c,fun v => mul_left_cancel₀ ne ?_⟩
  rw [g.equation,← eq]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
