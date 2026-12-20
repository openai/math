module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
/-!
# Lifting a tangent basis over an affine scheme
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.NumberTheory.Transcendence.AGp

variable {k R : Type} [CommRing k] [CommRing R]
  {G : AGp (Sp k)} [Smooth G.alg.π]

namespace TanBasis

variable {ι : Type} (b : Module.Basis ι k (G.Tan (Sp.pt (.id k))))

private def baseChange (s : k →+* R) : Module.Basis ι R (G.Tan (Sp.pt s)) :=
  (G.isBC_tanMap s (by rw [Sp.pt_map, RingHom.comp_id])).basis b

private lemma baseChange_id : baseChange b (.id k) = b := by
  apply DFunLike.ext
  intro i
  rw [baseChange, IsBC.basis_apply, tanMap_id]

variable [Finite ι]

private def fromGlobal : G.TanBasis ι where
  coord s := (baseChange b s).equivFun
  naturality := by
    have := Fintype.ofFinite ι
    intro R R' _ _ s s' φ h v
    subst s'
    apply (baseChange b _).equivFun.symm.injective
    obtain ⟨w,rfl⟩ := (baseChange b s).equivFun.symm.surjective v
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    simp only [Module.Basis.equivFun_symm_apply, map_sum, LinearMap.map_smulₛₗ,
      Function.comp_apply, baseChange, IsBC.basis_apply, tanMap_tanMap]

lemma exists_from_global :
    ∃ c : G.TanBasis ι, c.basis (.id k) = b := by
  refine ⟨fromGlobal b,?_⟩
  rw [basis]
  change Module.Basis.ofEquivFun (baseChange b _).equivFun = _
  rw [baseChange_id, Module.Basis.ofEquivFun_equivFun]

end TanBasis

variable (G) [Module.Free k (G.Tan (Sp.pt (.id k)))]

lemma exists_tanBasis [Nontrivial k] : ∃ d : ℕ, Nonempty (G.TanBasis (Fin d)) := by
  obtain ⟨c,_⟩ := TanBasis.exists_from_global (Module.finBasis k (G.Tan (Sp.pt (.id k))))
  exact ⟨_,⟨c⟩⟩

lemma exists_tanBasis_of_finrank [Nontrivial R] (s : k →+* R) (d : ℕ)
    (hd : Module.finrank R (G.Tan (Sp.pt s)) = d) :
    Nonempty (G.TanBasis (Fin d)) := by
  have := s.domain_nontrivial
  obtain ⟨d', ⟨b⟩⟩ := G.exists_tanBasis
  rw [Module.finrank_eq_card_basis (b.basis s), Fintype.card_fin] at hd
  exact hd ▸ ⟨b⟩

end OAI.NumberTheory.Transcendence.AGp
