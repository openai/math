module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur

/-!
# Inputs for computing strings
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur

variable {G ι : Type} [Group G]

def RationalSpectrum (Λ : Multiset ℂ) : Prop :=
  ∀ σ : ℂ →+* ℂ, Λ.map σ = Λ

/-- Spectrum of F on t-invariants. -/
def KerRoots (F t : G) (V : Rho G) (Λ : Multiset ℂ) : Prop :=
  ∃ (P : Submodule ℂ V) (h : ∀ ⦃x⦄, x ∈ P → V.ρ F x ∈ P),
    (∀ x, x ∈ P ↔ V.ρ t x = x) ∧
    ((V.ρ F).restrict h).charpoly.roots = Λ

def StringInput (r : Recipe ι) (d Q : ℕ) (F : G)
    (K : ι → Multiset ℂ) (Λ : Multiset ℂ) : Prop :=
  ∃ (t : G) (V : ι → Rho G) (W : Rho G),
    (∀ i, KerRoots F t (V i) (K i) ∧ Weights Q 1 (K i) ∧ RationalSpectrum (K i) ∧
      IsNilpotent ((V i).ρ t - 1) ∧
      (V i).ρ (t*F) = (V i).ρ (F*t^Q) ∧
      ((V i).roots F).map (fun z => (Q : ℂ)/z) = (V i).roots F) ∧
    Word V d W ∧
    (∀ g, W.char g = r.trace (fun i n => (V i).char (g ^ n))) ∧
    KerRoots F t W Λ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
