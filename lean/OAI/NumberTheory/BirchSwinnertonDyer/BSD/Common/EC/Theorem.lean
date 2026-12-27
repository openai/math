module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Parity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.Hold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.MakeRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tandem

/-!
The determinant result, in matrix coordinates.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand Function
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
variable {τ : Branch p} {y : E.cofShape → ℤ}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

open Comparator.Kato

/-- The tandem proof, starting with a system for the primitive character test. -/
theorem system_generates {W : WeierstrassCurve ℤ} (c : Chart E W p) (Z : c.Systems) :
    E.Generating p := by
  exact generates_tandem c Z

theorem chart_exists (E : EC ℚ) (p : Primes) : ∃ W, Nonempty (Chart E W p) := by
  obtain ⟨W,h⟩ := modelRig E
  obtain ⟨R⟩ := h p
  obtain ⟨c,_⟩ := R.chart_quay
  exact ⟨W,⟨c⟩⟩

theorem Kato.determinant (hz : E.Kato S τ y b z)
    {D : Screen (Λ p) (Γ × E.cofShape)}
    (hd : Model S (E.gear p (wind τ)) D) :
    let v := ![uncurry (E.mast y τ), uncurry (E.fare p (wind τ) S • z)]
    (∃ u, wedge v u ≠ 0) ∧
      ∃ c : (Λ p)ˣ, D.Credit v (algebraMap _ (Λ p) b * c) := by
  obtain ⟨W,⟨c⟩⟩ := chart_exists E p
  obtain ⟨Z⟩ := c.exists_system
  exact system_generates c Z hz hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
