module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Cloud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ModelThm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Drift.Integrate

/-!
Two-variable variant of cyclotomic divisibility by patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {τ : Branch p}
    {σ : RepMat Γ ι (PowerSeries (Λ p))} {v : ι → ℤ_[p]} {z : Γ → ι → PowerSeries (Λ p)}

/-- Integrated divisibility, allowing clouded denominators. -/
theorem Drift.payment (d : Drift S τ σ v z)
    {D : Screen _ _} (model : Model S σ D) :
    Pay (cloud p d.Vertical _)
      (wedge ![uncurry (post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ v)), uncurry z])
      D.psi := by
  exact d.of_empty d.empty model

/-- In particular, with vertical hypotheses we get integral divisibility
in two variables. -/
theorem Drift.credit (d : Drift S τ σ v z) (vert : d.Vertical)
    {D : Screen _ _} (model : Model S σ D) :
    ∃ h, D.Credit
      ![uncurry (post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ v)), uncurry z] h := by
  exact ((d.payment model).mono (fun _ h =>
    (mem_till _ _).mpr ((unit_cloud vert h).map _).ne_zero)).integral

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
