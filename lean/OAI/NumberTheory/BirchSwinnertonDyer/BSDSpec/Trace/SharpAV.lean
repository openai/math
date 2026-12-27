module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter Transfer Sums

/-- Accompanies `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.Cancellation` and `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.Nonvanishing`.
`Arithmetic` uses any lifts of *arithmetic* Frobenius. -/
def SharpAV : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : Points K), A.IsAV →
    ∀ {G : Type} [Group G] [Fintype G] (π : Galois K →* G),
    Function.Surjective π → IsOpen (π.ker : Set (Galois K)) →
    ∀ b : G → ℂ, ClassFn b → ∀ B, Budget ⊥ b B →
      let Z := cost K (2 * A.dim) B (1/2)
      (∀ D, IsEuler A D →
        ∀ φ : FinitePrime K → Galois K, (∀ v, ∃ w : Prolong v, w.Arithmetic (φ v)) →
        ∀ c, (∀ᶠ v in cofinite, c v = P7.trace D v * b (π (φ v))) →
          Rate (aggregate q c) (1/2) 0 0 Z) ∧
      ∀ τ : Rho (Galois K), τ.Artin → (∀ g, τ.char g⁻¹ = b (π g)) →
        ∀ D, P7.IsTwist A τ.ρ D →
          ∃ f, Log.SharpLog q D.factor (1/2) Z (maxBeta Z) f

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
