module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Base change on H¹-of-points

Independence from the prolongation, and transitivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory CRep

variable {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] (G : GS K) [G.LocallyFiniteType]

lemma galPtsRes_conjugate (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (g : GalAbs K) (h : ∀ x, j (g x) = i x) (x : G.galPts) :
    G.galPtsRes j (G.galPts.ρ g x) = G.galPtsRes i x := by
  apply (G.bc (algebraMap K L)).galPtsEquiv.injective
  rw [galPtsEquiv_galPtsRes, galPtsEquiv_galPtsRes, galPtsEquiv_ρ,
    smul_pts, mapPts_mapPts]
  rw [show j.comp g.toAlgHom = i from AlgHom.ext h]

lemma galResH1_indep (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    G.galResH1 i = G.galResH1 j := by
  obtain ⟨g, hg⟩ := exists_gal_precomp j i
  exact congrArg LinearMap.toAddMonoidHom (mapH1_conjugate _ _ g
    (fun τ => (eq_mul_inv_iff_mul_eq.mp (GalAbs.restrict_conj i j g hg τ)).symm)
    _ _ (G.galPtsRes_conjugate i j g hg))

variable [a : Algebra K M] [Algebra L M] [IsScalarTower K L M]

omit [G.LocallyFiniteType] in
lemma bc_eq_bc_bc :
    G.bc (algebraMap K M) = (G.bc (algebraMap K L)).bc (algebraMap L M) := by
  rw [IsScalarTower.algebraMap_eq K L M]; rfl

lemma galResH1_trans (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (c : G.galPts.H1) :
    (G.bc (algebraMap K L)).galResH1 j (G.galResH1 i c) =
      (eqToHom (G.bc_eq_bc_bc (L := L) (M := M))).onGalPts.H1 (G.galResH1 k c) := by
  have ha : a = Algebra.compHom M (algebraMap K L) := by
    apply Algebra.algebra_ext
    exact IsScalarTower.algebraMap_apply K L M
  subst a
  let : Algebra K M := Algebra.compHom M (algebraMap K L)
  let j' := j.restrictScalars K
  rw [G.galResH1_indep k (j'.comp i)]
  cases c with
  | mk z =>
    rw [galResH1_mk, galResH1_mk, galResH1_mk, Hom.H1_mk]
    apply congrArg H1.mk
    refine Z1.ext fun σ => ?_
    change G.mapPts j' (G.mapPts i (G.galPtsEquiv
        (z (GalAbs.restrict i (GalAbs.restrict j σ))))) =
      G.mapPts (j'.comp i) (G.galPtsEquiv (z (GalAbs.restrict _ σ)))
    have h : GalAbs.restrict (j'.comp i) σ =
        GalAbs.restrict i (GalAbs.restrict j σ) :=
      AlgEquiv.ext fun x => embedding_injective (j'.comp i) (by
        rw [GalAbs.restrict_apply, AlgHom.comp_apply, AlgHom.comp_apply,
          GalAbs.restrict_apply]
        exact (GalAbs.restrict_apply j σ _).symm)
    rw [mapPts_mapPts, h]

lemma galResH1_trans_zero (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (c : G.galPts.H1) :
    (G.bc (algebraMap K L)).galResH1 j (G.galResH1 i c) = 0 ↔ G.galResH1 k c = 0 := by
  rw [G.galResH1_trans i j k]
  exact EmbeddingLike.map_eq_zero_iff
    (f := (h1Congr (galPtsIso (eqToIso (G.bc_eq_bc_bc (L := L) (M := M))))))

lemma galResH1_eq_zero_of_factor (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (c : G.galPts.H1) (h : G.galResH1 i c = 0) :
    G.galResH1 k c = 0 := by
  rw [← G.galResH1_trans_zero i (GalAbs.lift L M), h, map_zero]


section Square
variable {F : Type} [Field F] [Algebra K F] [Algebra F M] [IsScalarTower K F M]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure M)
    (i' : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (j' : AlgebraicClosure F →ₐ[F] AlgebraicClosure M)

lemma galResH1_square (c : G.galPts.H1) :
    (G.bc (algebraMap K L)).galResH1 j (G.galResH1 i c) =
    (eqToHom ((G.bc_eq_bc_bc (L := F) (M := M)).symm.trans
      (G.bc_eq_bc_bc (L := L)))).onGalPts.H1
      ((G.bc (algebraMap K F)).galResH1 j' (G.galResH1 i' c)) := by
  let k := GalAbs.lift K M
  rw [G.galResH1_trans i j k, G.galResH1_trans i' j' k, ← LinearMap.comp_apply,
    ← Hom.H1_comp, ← onGalPts_comp, eqToHom_trans]

lemma galResH1_square_zero (c : G.galPts.H1) :
    (G.bc (algebraMap K L)).galResH1 j (G.galResH1 i c) = 0 ↔
    (G.bc (algebraMap K F)).galResH1 j' (G.galResH1 i' c) = 0 := by
  let k := GalAbs.lift K M
  rw [G.galResH1_trans_zero i j k, G.galResH1_trans_zero i' j' k]

end Square

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
