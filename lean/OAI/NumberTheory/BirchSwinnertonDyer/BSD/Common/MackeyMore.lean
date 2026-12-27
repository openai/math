module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mackey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Continuous

/-!
# Mackey decomposition, continuous and equivariant versions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section Algebraic

variable {H G D : Type*} [Group H] [Group G] [Group D]
variable {ι : Type*} {E : ι → Type*} [∀ i, Group (E i)]
variable {φ : H →* G} {ψ : D →* G} {l : ∀ i, E i →* H} {r : ∀ i, E i →* D}
    {t : ι → G} (sq : IsMackey φ ψ l r t)

namespace IsMackey
open Function _root_.Representation Representation
open scoped RepNotation

/-- Mackey as a representation equivalence. -/
def repEquiv {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k H V) :
    ((coind φ ρ).pull ψ) ≃ᵣ pi (fun i => coind (r i) (ρ.pull (l i))) :=
  .ofLinearEquiv (sq.equiv ρ) (fun d f => funext (sq.equiv_comm ρ d f))

include sq

/-- Mackey squares survive pushforward in a pullback square with surjective base. -/
theorem descend {L K : Type*} [Group L] [Group K]
    (p : G →* K) (q : H →* L) (φ' : L →* K) (hp : Surjective p)
    (comm : ∀ h, p (φ h) = φ' (q h))
    (lift : ∀ g l, p g = φ' l → ∃ h, φ h = g ∧ q h = l) :
    IsMackey φ' (p.comp ψ) (fun i => q.comp (l i)) r (p ∘ t) := by
  have lift' (x : L) (i j) (d) (h : φ' x * p (t i) = p (t j) * p (ψ d)) :
      ∃ h, φ h * t i = t j * ψ d ∧ q h = x := by
    obtain ⟨h, hh, hh'⟩ := lift (t j * ψ d * (t i)⁻¹) x
      (by rw [map_mul, map_mul, map_inv, ← h, mul_inv_cancel_right])
    exact ⟨h, by rw [hh, inv_mul_cancel_right], hh'⟩
  exact {
    comm i e := by
      dsimp
      rw [← comm, ← map_mul, sq.comm, map_mul]
    cover k := by
      obtain ⟨g, rfl⟩ := hp k
      obtain ⟨h, i, d, rfl⟩ := sq.cover g
      exact ⟨q h, i, d, by rw [map_mul, map_mul, comm]; rfl⟩
    disjoint x i j d he := by
      obtain ⟨h, hh, _⟩ := lift' x i j d he
      exact sq.disjoint h i j d hh
    lift x i d he := by
      obtain ⟨h, hh, hh'⟩ := lift' x i i d he
      obtain ⟨e, rfl, he⟩ := sq.lift h i d hh
      exact ⟨e, hh', he⟩
  }

end IsMackey
end Algebraic

open Topology CategoryTheory

variable {R H G D : Type} [CommRing R] [Group H] [Group G] [Group D]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace D]
variable {ι : Type} {E : ι → Type} [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]

namespace CRep

variable [IsTopologicalGroup G] (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    (X : CRep R H)

/-- Evaluation at an intertwining element. -/
def coindEvalAt (ψ : D →ₜ* G) (l : D →ₜ* H) (t : G)
    (comm : ∀ d, φ (l d) * t = t * ψ d) :
    (X.coind φ hφ).res ψ ⟶ X.res l where
  hom := (LinearMap.proj t).comp (Representation.coindV φ.toMonoidHom X.ρ).subtype
  comm d f := by
    change f.1 (t * ψ d) = X.ρ (l d) (f.1 t)
    rw [← comm]
    exact f.2 _ _
  cont := (continuous_apply t).comp continuous_subtype_val

end CRep

/-- Mackey squares, shorthand for continuous homomorphisms. -/
abbrev IsCMackey (φ : H →ₜ* G) (ψ : D →ₜ* G)
    (l : ∀ i, E i →ₜ* H) (r : ∀ i, E i →ₜ* D) (t : ι → G) : Prop :=
  IsMackey φ.toMonoidHom ψ.toMonoidHom (fun i => (l i).toMonoidHom)
    (fun i => (r i).toMonoidHom) t

namespace IsCMackey

open CRep

variable [IsTopologicalGroup G] [IsTopologicalGroup D]
    {φ : H →ₜ* G} {ψ : D →ₜ* G}
    {l : ∀ i, E i →ₜ* H} {r : ∀ i, E i →ₜ* D} {t : ι → G}
    (sq : IsCMackey φ ψ l r t)
    (hφ : IsOpenEmbedding φ) (hr : ∀ i, IsOpenEmbedding (r i))
    (X : CRep R H)

/-- Mackey isomorphism of continuous representations. -/
def iso : (X.coind φ hφ).res ψ ≅ pi (fun i => (X.res (l i)).coind (r i) (hr i)) where
  hom := {
    hom := (sq.equiv X.ρ).toLinearMap
    comm := (sq.repEquiv X.ρ).comm
    cont := continuous_pi fun i =>
      (continuous_induced_rng (f := Subtype.val)).mpr (continuous_pi fun d =>
        (continuous_apply (t i * ψ d)).comp continuous_subtype_val)
  }
  inv := {
    hom := (sq.equiv X.ρ).symm.toLinearMap
    comm := (sq.repEquiv X.ρ).symm.comm
    cont := by
      apply (continuous_induced_rng (f := Subtype.val)).mpr
      apply continuous_pi
      intro g
      obtain ⟨h, i, d, rfl⟩ := sq.cover g
      change Continuous (fun f => ((sq.equiv X.ρ).symm f).1 _)
      simp only [sq.equiv_symm_apply]
      exact continuous_ρ continuous_const ((continuous_apply d).comp
        (continuous_subtype_val.comp (continuous_apply i)))
  }
  hom_inv_id := hom_ext (sq.equiv X.ρ).symm_apply_apply
  inv_hom_id := hom_ext (sq.equiv X.ρ).apply_symm_apply

theorem iso_apply (f) (i) (d) :
    ((sq.iso hφ hr X).hom f i).1 d = f.1 (t i * ψ d) := rfl

end IsCMackey
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
