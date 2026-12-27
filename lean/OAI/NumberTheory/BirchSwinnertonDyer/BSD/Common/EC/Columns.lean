module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ModelThm

/-!
# The columns; standing criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
open Function

variable {p : Primes}

/-- Mast and support-adjusted interior column. -/
def columns (E : EC ℚ) (S : Finset Primes) (τ : Branch p) (y : E.cofShape → ℤ)
    (z : Γ → E.cofShape → Λ p) : Fin 2 → (Γ × E.cofShape) → Λ p :=
  ![uncurry (E.mast y τ), uncurry (E.fare p (wind τ) S • z)]

/-- Full row rank at the generic point, for some eligible support/model. -/
def Stands (E : EC ℚ) (τ : Branch p) : Prop :=
  ∃ S D, E.Eligible p S ∧ Model S (E.gear p (wind τ)) D ∧ D.volume ≠ ⊥

variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}

lemma Eligible.model (hs : E.Eligible p S) (τ : Branch p) :
    ∃ D, Model S (E.gear p (wind τ)) D :=
  exists_model hs.mem (hs.ready_wind τ)

lemma Vane.mast_axis_ne (hy : E.Vane (Brand.sign τ) y) (hh : E.axle p h ≠ 0) :
    E.mast y τ (axis h) ≠ 0 := by
  rw [EC.mast, post_mulVec]
  intro hz
  have ha : algebraMap ℤ_[p] (Λ p) (E.axle p h) ≠ 0 :=
    (map_ne_zero_iff _ PowerSeries.C_injective).mpr hh
  rw [← Matrix.mulVec_zero (E.gear p (wind τ) (axis h) - 1)] at hz
  have e := E.axis_injective p (wind τ) (IsRegular.of_ne_zero ha) hz
  exact hy.ne_zero (by ext i; simpa using congrArg PowerSeries.constantCoeff (congrFun e i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
