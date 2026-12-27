module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Forms


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CategoryTheory Abelian
open scoped TensorProduct

variable {N : ℕ} (a : ℕ → ℂ) (η : DirichletCharacter ℂ N)

abbrev Emb := E a →ₐ[ℚ] ℂ

variable {a η}

def coeff (σ : Emb a) (n : ℕ) : ℂ := σ (toE a n)

def neb (em : etaMem a η) (σ : Emb a) (n : ℕ) : ℂ :=
  σ (toEta em n)

/-- An associated abelian variety. -/
structure Associated (em : etaMem a η)
    (A : Points ℚ) (ρ : E a →ₐ[ℚ] ℚ ⊗[ℤ] End A)
    (e : Emb a → A.Coeff) : Prop where
  av : A.IsAV
  dim : A.dim = Module.finrank ℚ (E a)
  gallery : Gallery ρ e
  attaches (σ) : Attached (coeff σ) (neb em σ) A (e σ)

/-- The classical Dirichlet series. -/
def Mellin (u : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 3/2 < s.re → HasSum (fun n : ℕ => u n / (n:ℂ)^s) (f s)) ∧
    analyticOrderAt f 1 = r

variable (a η)

/-- Scope:
* realizations, twists, and orders (`Note`; use `Artin` on
  `match_twist`);
* conjugation symmetry of orders and ranks (`Scale`);
* classical Dirichlet series order at 1. -/
structure Songbook : Prop where
  finite : FiniteDimensional ℚ (E a)
  em : etaMem a η
  extension (σ : Emb a) : ∃ ω : ℂ ≃+* ℂ, ∀ x : E a, ω ↑x = σ x
  conjugates (ω : ℂ ≃+* ℂ) : Eigen (ω ∘ a) (η.ringHomComp ω.toRingHom)
  associated : ∃ A ρ e, Associated em A ρ e
  result (A ρ e) : Associated em A ρ e →
    ∀ σ,
      Note (coeff σ) (neb em σ) N A (e σ) ∧
      Mellin (coeff σ) (multiplicity A (e σ) (unit ℚ).ρ)

structure Theorem : Prop where
  forms {N : ℕ} [NeZero N] (a : ℕ → ℂ) (η : DirichletCharacter ℂ N) :
    Eigen a η → Songbook a η
  general {k : Type} [Field k] [NumberField k] (A : Points k)
    {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    (ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] End A) : A.IsAV → Scale A ρ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
