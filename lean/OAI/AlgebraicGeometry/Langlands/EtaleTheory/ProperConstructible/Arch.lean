module

public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-!
# Proper constructibility and cohomological dimension (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

/-- Target of K: proper finiteness. Constructibility tested on Noetherian
schemes (so our formulation applies even for non-Noetherian bases).
Only prime-power torsion with invertible prime. -/
class ProperConstructible : Prop where
  image {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} {ℓ n : ℕ} [Fact ℓ.Prime] {A : Sh etale X}
    (hf : Proper f) (inv : InvertibleOn Y ℓ)
    (hk : A.Killed (ℓ^n)) (hc : A.Constructible)
    (i) : (A.image f i).Constructible
  bounds {X Y : Spc} [NoetherianScheme Y] {f : X ⟶ Y} {ℓ : ℕ} [Fact ℓ.Prime]
    (hf : Proper f) (inv : InvertibleOn Y ℓ) :
    ∃ d : ℕ, ∀ {A : Sh etale X} {n : ℕ}, A.Killed (ℓ^n) → A.Constructible →
      ∀ i, d < i → ∀ q, Subsingleton ((A.image f i).pt q)
  finite {X : Spc} {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ spec K}
    {ℓ n : ℕ} [Fact ℓ.Prime] {A : Sh etale X}
    (hf : Proper f) (inv : InvertibleOn (spec K) ℓ)
    (hk : A.Killed (ℓ^n)) (hc : A.Constructible)
    (i) : Finite (A.H i)
  vanish {X : Spc} {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ spec K}
    {ℓ n : ℕ} [Fact ℓ.Prime] {A : Sh etale X}
    (hf : Proper f) (inv : InvertibleOn (spec K) ℓ)
    (hk : A.Killed (ℓ^n)) (hc : A.Constructible)
    (i) (small : ∀ p, Nontrivial (A.pt p) → 2 * dimCl p.loc < (i : ℕ)) :
    Subsingleton (A.H i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
