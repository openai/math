module

public import OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Transfer
import OAI.NumberTheory.Langlands.Carta.Closure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.CartaStock

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.NumberField _root_.Topology Bridge

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

def ConjugateUnitary (g : GLC n) : Prop :=
  ∃ p : GLC n, (p * g * p⁻¹).val ∈ unitary _

def Unramified (B : Atlas C n) (π : Global C n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

/-- All cusps have Hecke data almost everywhere, and at every spherical place. -/
def Regular (A : ∀ n, Atlas C n) : Prop :=
  ∀ n, n ≠ 0 → (A n).Sound ∧ ∀ π, (A n).Cusp π →
    (∀ᶠ v in cofinite, Unramified (A n) π v) ∧
    ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ → Unramified (A n) π v

/-- Transfer along a continuous homomorphism from a product of general linear groups.
The target is an isobaric sum of cusps with the prescribed Satake parameters. -/
theorem langlandsFunctoriality (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      (∀ n, n ≠ 0 → ∃ π, (A n).Cusp π) ∧
      ∀ (d : ℕ) (n : Fin d → ℕ) (m : ℕ) (π : ∀ j, Global C (n j))
        (r : (∀ j, GLC (n j)) →ₜ* GLC m),
        (∀ j, n j ≠ 0) → m ≠ 0 → (∀ j, (A (n j)).Cusp (π j)) →
        ∃ (k : ℕ) (b : Fin k → ℕ) (τ : ∀ i, Global C (b i)),
          (∀ i, b i ≠ 0) ∧ ∑ i, b i = m ∧ (∀ i, (A (b i)).Cusp (τ i)) ∧
          ∀ v, (∀ j, Unramified (A (n j)) (π j) v) →
            ∃ (S : ∀ j, GLC (n j)) (α : Fin k → Multiset ℂ),
              (∀ j, ConjugateUnitary (S j) ∧ (A (n j)).SatakeMatch (π j) v (roots (S j))) ∧
              ConjugateUnitary (r S) ∧ roots (r S) = ∑ i, α i ∧
              ∀ i, (A (b i)).SatakeMatch (τ i) v (α i) := by
  obtain ⟨t, _, _, _⟩ := GlobalLanglandsGroup.Fun.cartaStock
  have transfer : Carta.LanglandsCorrespondence.Transfer (Carta.atlas F) :=
    Carta.LanglandsCorrespondence.transfer Carta.haveDictionary t
  have hb (n : ℕ) (hn : n ≠ 0) : (Carta.atlas F n).Charter := by
    let _ : NeZero n := ⟨hn⟩
    exact (Carta.autRH F).charter n
  refine ⟨completions F, fun n => atlas (Carta.atlas F n), ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨sound _ (hb n hn), ?_⟩
    intro π hp
    have r := (hb n hn).regular π ((cusp _).mp hp)
    refine ⟨r.cofinite.mono fun v hv => hv.imp fun _ => (satake _).mpr, ?_⟩
    intro v σ hs hk
    obtain ⟨α, _, _, e⟩ := r.eigen v σ ((component _).mp hs) hk
    exact ⟨α, (satake _).mpr ((e α).mpr rfl)⟩
  · intro n hn
    let _ : NeZero n := ⟨hn⟩
    obtain ⟨π, hp⟩ := (Carta.autRH F).exists_cusp n
    exact ⟨π, (cusp _).mpr hp⟩
  · intro d n m π r hn hm hπ
    obtain ⟨k, b, τ, hb', e, ht, hv⟩ :=
      transfer d n m π r hn hm (fun j => (cusp _).mp (hπ j))
    refine ⟨k, b, τ, hb', e, fun i => (cusp _).mpr (ht i), ?_⟩
    intro v h
    obtain ⟨S, α, hs, hr, he, ha⟩ := hv v (fun j => (h j).imp fun _ => (satake _).mp)
    exact ⟨S, α, fun j => ⟨(hs j).1, (satake _).mpr (hs j).2⟩,
      hr, he, fun i => (satake _).mpr (ha i)⟩

end OAI.NumberTheory.Langlands.Challenges
