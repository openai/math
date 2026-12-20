module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Module

class Determinant : Prop where
  geometry {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
    {ℓ : ℕ} [Fact ℓ.Prime] (hl : (ℓ : k) ≠ 0) (a : G.AbVar)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω)
    {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) (f : G ⟶ G) :
    let r := LinearMap.det (Tate.map ℓ (f.pt (Sp.pt i)))
    finrank ℚ_[ℓ] (Tate.V (G.pt (Sp.pt i)) ℓ) = 2*d ∧
    (r ≠ 0 → Surjective f.alg.hom) ∧
    ∀ [AlgebraicGeometry.IsFinite f.alg.hom] [AlgebraicGeometry.Flat f.alg.hom] {N : ℕ},
      (∀ y, f.alg.hom.finrank y = N) → r = N

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
