module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ModelThm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Def
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Ends

/-!
Main cyclotomic divisibility results by patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology

/-- **Cyclotomic divisibility**, rank 2 (elliptic curves).

For the twisted representation on a branch let D be any relative model.
For a cocycle coming from an Euler system multiply by the Euler factors
at S away from p, then wedge with an integral coboundary from infinity.
At a center away from characteristic p (or any center, under
`Vertical`), the result is an integral multiple of the Plücker tuple
of D locally. -/
theorem cyclotomic_divisibility {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]} {z : Γ → ι → Λ p}
    (dim : Fintype.card ι = 2) (frame : Frame S ρ P (sign τ))
    (opener : Opener ρ (sign τ))
    (euler : Euler S ρ τ z)
    {D : Screen (Λ p) (Γ × ι)} (model : Model S (lead ρ τ) D)
    (v : ι → ℤ_[p]) (hv : (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v)
    {k : Type} [Field k] (π : Λ p →+* k)
    (vert : (p.val : k) = 0 → Vertical ρ (sign τ)) :
    Pay (till π)
      (wedge
        ![uncurry (post (lead ρ τ) (algebraMap ℤ_[p] (Λ p) ∘ v)),
          uncurry (product S P (algebraMap ℤ_[p] (Λ p)) (wind τ) • z)])
      D.psi := by
  exact euler.duo_pay dim frame v hv opener model π vert

/-- **Cyclotomic divisibility**, Tate variant for p ≥ 3. -/
theorem tate_divisibility {p : Primes} (hp : 3 ≤ p.val)
    {τ : Branch p} (parity : sign τ = 1) {z : Γ → Unit → Λ p}
    (euler : Euler {p} (tate p) τ z)
    {D : Screen (Λ p) (Γ × Unit)} (model : Model {p} (lead (tate p) τ) D) :
    ∃ h, D.Credit ![uncurry z] h := by
  exact euler.solo_credit hp parity model

/-- **Cyclotomic divisibility**, rank 1 with latch. -/
theorem one_divisibility {p : Primes}
    {S : Finset Primes} {ρ : RepMat Γ Unit ℤ_[p]}
    {τ : Branch p} {z : Γ → Unit → Λ p}
    (frame : Frame S ρ (fun _ => 1) (sign τ))
    (vert : Vertical ρ (sign τ)) (latch : Latch ρ)
    (euler : Euler S ρ τ z)
    {D : Screen (Λ p) (Γ × Unit)} (model : Model S (lead ρ τ) D) :
    ∃ h, D.Credit ![uncurry z] h := by
  exact euler.one_credit frame vert latch model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
