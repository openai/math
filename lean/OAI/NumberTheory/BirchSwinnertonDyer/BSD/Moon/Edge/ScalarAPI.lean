module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Diagonal

/-!
# Geometry for the scalar trace
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land

variable {k : Type} [Field k] [Finite k] {X U : Land}

theorem compact {f : X ⟶ U} (het : Et f) (hfin : FinMap f)
    {i : U ⟶ affine Unit (spec k)} (hi : Op i)
    [ConnectedSpace X.scm] :
    ∃ (Y : Land) (g : Y ⟶ spec k) (j : X ⟶ Y), Good g ∧
      IsIntegral Y.scm ∧ topologicalKrullDim Y.scm ≤ 1 ∧ Op j ∧
      j ≫ g = f ≫ i ≫ axis Unit (spec k) :=
  compact_impl het hfin hi

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable {Y C D : Land} {g : Y ⟶ spec k}
variable {a : C ⟶ Y} {x : C ⟶ spec K} {σ : spec K ⟶ spec k} {p q : D ⟶ C}

theorem diagonal (hg : Good g) (bc : PB a x g σ)
    (F : C ⟶ C) (hF : F ≫ x = x) (eF : F ≫ a = a ≫ Frob g)
    (sq : PB p q x x) :
    ∃ (L : D.Pic) (deg : C.Pic →+ ℤ),
      (∀ (E : Land) (h : E ⟶ D), (∀ z, p (h z) ≠ q (h z)) → h.pic L = 0) ∧
      (∀ (s : Sections x) (h : C ⟶ D),
        h ≫ p = x ≫ s.val → h ≫ q = 𝟙 C → deg (h.pic L) = 1) ∧
      (∀ h : C ⟶ D,
        h ≫ p = F → h ≫ q = 𝟙 C → deg (h.pic L) = Nat.card (Sections g)) :=
  diagonal_impl hg bc F hF eF sq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge
