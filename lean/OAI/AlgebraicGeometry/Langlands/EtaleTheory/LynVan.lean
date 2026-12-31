module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Van
public import OAI.NumberTheory.Langlands.AG.Lyn

/-! # Property V for the projective line -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG

public class LynVan : Prop where
  here (ℓ : ℕ) [Fact ℓ.Prime] (R : Type) [CommRing R] [IsLocalRing R] [StrictLocal R] :
    IsUnit (ℓ : R) → Here ℓ (Lyn.π (spec R))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
