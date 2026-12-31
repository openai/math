module

public import OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Closure

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.NumberField Topology Bridge

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

/-- Raw test for no proper nontrivial invariant subspaces;
used at positive rank, where this means irreducible. -/
def Irreducible {G : Type} [Group G] (ρ : G →* GLC n) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V) →
      V = ⊥ ∨ V = ⊤

def Unramified (B : Atlas C n) (π : Global C n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

def Above (w : FinPlace E) (v : FinPlace F) : Prop := w.asIdeal.LiesOver v.asIdeal

def Inertia (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ • x - x ∈ w.asIdeal

/-- Geometric Frobenius lift (in a Galois extension, with w above v). -/
def Geometric (v : FinPlace F) (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ⁻¹ • x - x ^ v.q ∈ w.asIdeal
end

/-- All cusps have Hecke data almost everywhere, and at every spherical place. -/
def Regular (A : ∀ n, Atlas C n) : Prop :=
  ∀ n, n ≠ 0 → (A n).Sound ∧ ∀ π, (A n).Cusp π →
    (∀ᶠ v in cofinite, Unramified (A n) π v) ∧
    ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ → Unramified (A n) π v

/-- Strong Artin over a number field, including the exact unramified locus
and equality of Satake parameters with geometric Frobenius eigenvalues. -/
theorem strongArtin (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
        (∀ v : FinPlace F, ∃ w : FinPlace E, Above w v) ∧
        (∀ (v : FinPlace F) (w : FinPlace E), Above w v → ∃ σ, Geometric v w σ) ∧
        ∀ n : ℕ, n ≠ 0 → ∀ ρ : Gal(E/F) →* GLC n, Irreducible ρ →
          ∃ π, (A n).Cusp π ∧
            ∀ v (w : FinPlace E), Above w v →
              (Unramified (A n) π v ↔ ∀ σ, Inertia w σ → ρ σ = 1) ∧
              (Unramified (A n) π v → ∀ σ, Geometric v w σ →
                (A n).SatakeMatch π v (roots (ρ σ))) := by
  obtain ⟨B, hb, h, _⟩ := Carta.LanglandsCorrespondence.transfers F
  refine ⟨completions F, fun n => atlas (B n), ?_, ?_⟩
  · intro n hn
    refine ⟨sound _ (hb n hn), ?_⟩
    intro π hp
    have r := (hb n hn).regular π ((cusp _).mp hp)
    refine ⟨r.cofinite.mono fun v hv => hv.imp fun _ => (satake _).mpr, ?_⟩
    intro v σ hs hk
    obtain ⟨α, _, _, e⟩ := r.eigen v σ ((component _).mp hs) hk
    exact ⟨α, (satake _).mpr ((e α).mpr rfl)⟩
  · intro E _ _ _ _
    obtain ⟨hw, hσ, hρ⟩ := h E
    refine ⟨hw, hσ, ?_⟩
    intro n hn ρ hi
    obtain ⟨π, hp, hm⟩ := hρ n hn ρ hi
    refine ⟨π, (cusp _).mpr hp, ?_⟩
    intro v w hv
    obtain ⟨hr, he⟩ := hm v w hv
    have hu : Unramified (atlas (B n)) π v ↔ Carta.LanglandsCorrespondence.Unramified (B n) π v :=
      exists_congr fun _ => satake _
    exact ⟨hu.trans hr, fun u σ hs => (satake _).mpr (he (hu.mp u) σ hs)⟩

end OAI.NumberTheory.Langlands.Challenges
