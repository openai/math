module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ProofsDecomposition

/-!
Decomposition of a smooth geometrically connected finite type commutative
affine group over a perfect field of positive characteristic, and point count
in the unipotent case.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K]

lemma exists_torus_prod [PerfectField K] (hp : 0 < ringChar K)
    (G : GS K) [G.GeomConnected] [G.IsSmooth] [G.FiniteType]
    (h : AlgebraicGeometry.IsAffine G.scheme.left) :
    ∃ T U : GS K, T.IsTorus ∧ U.GeomConnected ∧ U.IsSmooth ∧ U.FiniteType ∧
      AlgebraicGeometry.IsAffine U.scheme.left ∧ (∃ m : ℕ, ringChar K ^ m • 𝟙 U = 0) ∧
      Nonempty (G ≅ T.prod U) := by
  exact exists_torus_prod_aux hp G h

lemma card_points_unipotent [Finite K] (G : GS K)
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType]
    (h : AlgebraicGeometry.IsAffine G.scheme.left)
    (e : ∃ m : ℕ, ringChar K ^ m • 𝟙 G = 0) :
    Nat.card (G.pts K) = Nat.card K ^ G.dim := by
  exact card_points_unipotent_aux G h e

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
