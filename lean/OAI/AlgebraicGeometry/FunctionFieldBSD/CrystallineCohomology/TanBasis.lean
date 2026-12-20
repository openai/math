module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
/-!
# Trivialization of tangent over an affine base

Coordinate choice natural with respect to arbitrary test rings. For
smooth groups this amounts to a basis of global tangent sections.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [CommRing k]

structure TanBasis (G : AGp (Sp k)) (ι : Type) where
  coord {R : Type} [CommRing R] (s : k →+* R) :
    G.Tan (Sp.pt s) ≃ₗ[R] (ι → R)
  naturality {R R' : Type} [CommRing R] [CommRing R'] {s : k →+* R} {s' : k →+* R'}
    (φ : R →+* R') (h : φ.comp s = s') (v : G.Tan (Sp.pt s)) :
    coord s' (G.tanMap φ (by rw [Sp.pt_map,h]) v) =
      φ ∘ coord s v

namespace TanBasis
variable {G : AGp (Sp k)} {ι : Type} (b : G.TanBasis ι)
  {R R' : Type} [CommRing R] [CommRing R'] {s : k →+* R} {s' : k →+* R'}

lemma coord_tanMap (φ : R →+* R') (h : (Sp.pt s).map φ = Sp.pt s')
    (v : G.Tan (Sp.pt s)) :
    b.coord s' (G.tanMap φ h v) = φ ∘ b.coord s v := by
  apply b.naturality
  simpa only [Sp.pt_map, Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom h

lemma tanMap_coord_symm (φ : R →+* R') (h : (Sp.pt s).map φ = Sp.pt s') (v : ι → R) :
    G.tanMap φ h ((b.coord s).symm v) = (b.coord s').symm (φ ∘ v) := by
  apply (b.coord s').injective
  rw [coord_tanMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def basis [Finite ι] (s : k →+* R) : Module.Basis ι R (G.Tan (Sp.pt s)) :=
  .ofEquivFun (b.coord s)

@[simp] lemma equivFun_basis [Finite ι] (s : k →+* R) :
    (b.basis s).equivFun = b.coord s :=
  Module.Basis.equivFun_ofEquivFun ..

lemma coord_basis [Finite ι] [DecidableEq ι] (s : k →+* R) (i j : ι) :
    b.coord s (b.basis s i) j = if i = j then 1 else 0 := by
  rw [← equivFun_basis, Module.Basis.equivFun_self]

lemma tanMap_basis [Finite ι] (φ : R →+* R') (h : (Sp.pt s).map φ = Sp.pt s') (i : ι) :
    G.tanMap φ h (b.basis s i) = b.basis s' i := by
  classical
  apply (b.coord s').injective
  rw [coord_tanMap]
  ext j
  simp only [Function.comp_apply, coord_basis]; split <;> simp

lemma coord_symm_eq_sum [Fintype ι] (s : k →+* R) (v : ι → R) :
    (b.coord s).symm v = ∑ i, v i • b.basis s i := by
  rw [← equivFun_basis, Module.Basis.equivFun_symm_apply]

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
