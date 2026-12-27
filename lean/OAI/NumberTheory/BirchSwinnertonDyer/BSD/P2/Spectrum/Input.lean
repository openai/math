module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

open CategoryTheory SharedCat Filter Ops
universe u v

-- Separate universe parameters for objects and morphisms.
/-- A mesh in a category with tensor functional. -/
structure Realization {d : Type} [Fintype d] (P : Shifts d)
    (S : Finset P.Letter) (E : Finset P.EqIdx) (B K : ℕ) (δ : ℝ)
    (n cap : ℕ) (powers : Set ℕ) where
  C : Type u
  [cat : Category.{v} C]
  [pa : Preadditive C]
  [lin : Linear ℚ C]
  [tensor : MonoidalCategory C]
  [bilin : MonoidalPreadditive C]
  ω : Gauss.ArrayFun d C
  F : C
  pos : 0 < ω.size (𝟙 F)
  mesh : Mesh P S E B K δ n cap powers (End F)

attribute [instance] Realization.cat Realization.pa Realization.lin
  Realization.tensor Realization.bilin

/-- Laurent realizations hypothesis to spectral extension. -/
def Realizes {d : Type} [Fintype d] (P : Shifts d)
    (cap : ℕ → ℕ) (powers : Set ℕ) : Prop :=
  ∀ (S : Finset P.Letter) (E : Finset P.EqIdx), (∀ e ∈ E, P.uses e ⊆ S) →
    ∃ B K, ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      Nonempty (Realization.{u,v} P S E B K δ n (cap n) powers)

lemma Realizes.mono {d : Type} [Fintype d] {P : Shifts d} {c c' ks ks'}
    (h : Realizes.{u,v} P c ks) (hc : c ≤ c') (hk : ks ⊆ ks') : Realizes.{u,v} P c' ks' := by
  intro S E hE
  obtain ⟨B,K,h⟩ := h S E hE
  refine ⟨B,K,fun δ hδ => (h δ hδ).mono ?_⟩
  rintro n ⟨m⟩
  exact ⟨{ m with mesh := m.mesh.relax (hc n) hk }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
