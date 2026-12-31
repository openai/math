module

public import OAI.NumberTheory.Langlands.AG.WPCone
public import OAI.NumberTheory.Langlands.AG.NormalDefs

/-! # Normality of weighted projective space -/

public section
namespace OAI.NumberTheory.Langlands.AG.WP

class NormalAPI : Prop where
  normal {k : Type} [CommRing k] {X : Space k} {I : Type} [Finite I]
      (w : Weights I) {E : I → QC X} (h : ∀ i, (E i).IsBundle) (hx : NormalP X) :
    NormalP (space w E)

export NormalAPI (normal)

end OAI.NumberTheory.Langlands.AG.WP
