module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart

/-!
# Uniform bound on relative tangent dimensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R : Type} [CommRing R]

lemma exists_bound_tangent (X : Sch R) [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom] :
    ∃ N : ℕ, ∀ {A : Type} [CommRing A] [IsLocalRing A] {f : R →+* A} (x : X.pt f),
      Module.finrank A (X.Tangent x) ≤ N := by
  have h (p : X.scheme.left) : ∃ (c : X.AffChart) (n : ℕ) (t : Fin n → c.S),
      p ∈ c.opens ∧ Etale (c.toAffine t).scheme.left := by
    obtain ⟨K, _, f, x, rfl⟩ := exists_support_field p
    obtain ⟨c, n, t, hx, e⟩ := X.exists_etale_chart x
    exact ⟨c, n, t, (c.contains_iff x).mp hx, e⟩
  choose c n t hn he using h
  obtain ⟨s, hs⟩ := (show IsAtlas c from fun p => ⟨p, hn p⟩).exists_finite
  refine ⟨s.sup n, ?_⟩
  intro A _ _ f x
  obtain ⟨p, hp⟩ := hs.exists_contains x
  rw [(c p).finrank_tangent hp (t p) (he p), Nat.card_fin]
  exact Finset.le_sup p.property

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
