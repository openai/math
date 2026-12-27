module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
Unbundled analytic framework for holomorphic modular forms and relatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane Function.Periodic
open scoped ModularForm MatrixGroups Manifold

def Period (w : ℝ) (f : ℍ → ℂ) : Prop := ∀ z, f (w +ᵥ z) = f z

def qcoef (w : ℝ) (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion w f).coeff n

def QSeries (w : ℝ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => a n * qParam w z ^ n) (f z)

def qsum (w : ℝ) (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑' n, a n * qParam w z ^ n

def PolyGrowth (a : ℕ → ℂ) : Prop := Bound.Poly (fun n : ℕ => n) (fun n => ‖a n‖)

def radius (z : ℍ) : ℝ := ‖(z:ℂ)‖ + z.im⁻¹

structure Controlled (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  growth : Bound.Poly radius (fun z => ‖f z‖)

def Invariant (Γ : Subgroup SL(2,ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[k] γ = f

def Vanishing (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ), IsZeroAtImInfty (f ∣[k] γ)

structure IsForm (Γ : Subgroup SL(2,ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop where
  controlled : Controlled f
  invariant : Invariant Γ k f

structure IsCuspForm (Γ : Subgroup SL(2,ℤ)) (k : ℤ) (f : ℍ → ℂ)
    : Prop extends form : IsForm Γ k f where
  vanishing : Vanishing k f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
