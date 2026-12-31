module

public import OAI.NumberTheory.Langlands.ED.Section.Elliptic
public import OAI.NumberTheory.Langlands.ED.Standard

/-! Elliptic equivalence in the standard ensemble. -/

public section

namespace OAI.NumberTheory.Langlands.ED.Standard

open AG Division Section Section.Geo

variable {d : Type} [Fintype d] {R : Ac} {T : Target R}

theorem elliptic_isScheme : IsScheme (TE d) :=
  (GeometryLaw.ample (ample_positive d)).isScheme

attribute [local instance] elliptic_isScheme

theorem elliptic_hasEmbeddings : HasEmbeddings d := hasEmbeddings

theorem elliptic (ht : T.Effective) :
    EllipticEquivalence d T := ellipticEquivalence ht

end OAI.NumberTheory.Langlands.ED.Standard
