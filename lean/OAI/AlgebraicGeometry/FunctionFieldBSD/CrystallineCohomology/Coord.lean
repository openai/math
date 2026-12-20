module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanI
/-!
# Adapted tangent coordinates for a vector extension

We index the coordinates by the disjoint union of quotient (Lie)
and vector coordinates, both of size n for UVEs here.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {k R : Type} [CommRing k] [CommRing R] {A : AGp (Sp k)} {U : A.UVE}

/-- Tangent trivializations respecting the exact sequence. -/
structure Coord (U : A.UVE) where
  aBasis : A.TanBasis (Fin U.n)
  eBasis : U.E.TanBasis (Fin U.n ⊕ Fin U.n)
  fst_coord {R : Type} [CommRing R] (s : k →+* R) (x : U.E.Tan (Sp.pt s)) :
    eBasis.coord s x ∘ Sum.inl = aBasis.coord s (U.p.tanPt _ x)
  coord_tanI {R : Type} [CommRing R] (s : k →+* R) (v : Fin U.n → R) :
    eBasis.coord s (U.tanI _ v) = Sum.elim (0 : Fin U.n → R) v

namespace Coord

lemma tan_coord_symm (c : Coord U) (s : k →+* R) (x : Fin U.n ⊕ Fin U.n → R) :
    U.p.tanPt _ ((c.eBasis.coord s).symm x) =
      (c.aBasis.coord s).symm (x ∘ Sum.inl) := by
  apply (c.aBasis.coord s).injective
  rw [← fst_coord]
  simp

lemma coord_symm_snd (c : Coord U) (s : k →+* R) (v : Fin U.n → R) :
    (c.eBasis.coord s).symm (Sum.elim 0 v) = U.tanI _ v := by
  apply (c.eBasis.coord s).injective
  rw [coord_tanI, LinearEquiv.apply_symm_apply]

end Coord
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
