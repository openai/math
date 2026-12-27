module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Galois action on geometric points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K] (G : GS K) {H J : GS K}
  [G.LocallyFiniteType] [H.LocallyFiniteType] [J.LocallyFiniteType]

/-- Geometric points (over the algebraic closure), as discrete Galois module.
Used for cohomology in characteristic zero.

This is not reducible: the topology here is discrete irrespective of the
usual topology on points induced by any topology on the algebraic closure. -/
def galPts : CRep ℤ (GalAbs K) :=
  CRep.discrete (Representation.ofDistribMulAction ℤ _ (G.pts (AlgebraicClosure K)))
    (G.gal_eventually_smul ·)

instance : DiscreteTopology G.galPts := ⟨rfl⟩

/-- Forgetting the action: identity on points. -/
def galPtsEquiv : G.galPts ≃+ G.pts (AlgebraicClosure K) := .refl _

@[simp]
lemma galPtsEquiv_ρ (σ : GalAbs K) (x : G.galPts) :
    G.galPtsEquiv (G.galPts.ρ σ x) = σ • G.galPtsEquiv x := rfl

/-- Inclusion of rational points into the Galois module of geometric points. -/
def galPoint : G.pts K →+ G.galPts := G.extend K (AlgebraicClosure K)

@[simp]
lemma galPtsEquiv_galPoint (x : G.pts K) :
    G.galPtsEquiv (G.galPoint x) = G.extend K (AlgebraicClosure K) x := rfl

lemma galPoint_injective : Function.Injective G.galPoint :=
  G.extend_injective _ _

@[simp] lemma ρ_galPoint (σ : GalAbs K) (x : G.pts K) :
    G.galPts.ρ σ (G.galPoint x) = G.galPoint x :=
  G.smul_extend σ x

lemma galPoint_surj [CharZero K] (y : G.galPts) (hy : ∀ σ, G.galPts.ρ σ y = y) :
    ∃ x, G.galPoint x = y :=
  G.gal_descend (G.galPtsEquiv y) hy

section Functor

variable {G}

/-- Map on Galois modules of points. -/
def NatHom.onGalPts (u : G ⟶ H) : G.galPts ⟶ H.galPts :=
  CRep.Hom.ofAdd (u.onPts (AlgebraicClosure K)) u.onPts_smul continuous_of_discreteTopology

@[simp] lemma galPtsEquiv_onGalPts (u : G ⟶ H) (x : G.galPts) :
    H.galPtsEquiv (u.onGalPts x) = u.onPts _ (G.galPtsEquiv x) := rfl

lemma NatHom.onGalPts_galPoint (u : G ⟶ H) (x : G.pts K) :
    u.onGalPts (G.galPoint x) = H.galPoint (u.onPts _ x) :=
  u.onPts_mapPts _ _

@[simp] lemma onGalPts_id : (𝟙 G : G ⟶ G).onGalPts = 𝟙 G.galPts := rfl

lemma onGalPts_comp (u : G ⟶ H) (v : H ⟶ J) :
    (u ≫ v).onGalPts = u.onGalPts ≫ v.onGalPts := rfl

@[simp] lemma onGalPts_zero : (0 : G ⟶ H).onGalPts = 0 := rfl

lemma onGalPts_add (u v : G ⟶ H) :
    (u + v).onGalPts = u.onGalPts + v.onGalPts := rfl

/-- Action on Galois modules of points is additive. -/
def onGalPtsHom : (G ⟶ H) →+ (G.galPts ⟶ H.galPts) where
  toFun := NatHom.onGalPts
  map_zero' := onGalPts_zero
  map_add' := onGalPts_add

/-- Isomorphism on Galois modules of points. -/
@[simps]
def galPtsIso (e : G ≅ H) : G.galPts ≅ H.galPts where
  hom := e.hom.onGalPts
  inv := e.inv.onGalPts
  hom_inv_id := by rw [← onGalPts_comp, e.hom_inv_id, onGalPts_id]
  inv_hom_id := by rw [← onGalPts_comp, e.inv_hom_id, onGalPts_id]

end Functor

section Res

variable {L : Type} [Field L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

lemma mapPts_galRestrict (G : GS K) (σ : GalAbs L) (x : G.pts (AlgebraicClosure K)) :
    G.mapPts i (GalAbs.restrict i σ • x) = σ.restrictScalars K • G.mapPts i x := by
  rw [G.smul_pts, G.smul_pts, G.mapPts_mapPts, G.mapPts_mapPts]
  congr 2
  exact AlgHom.ext <| GalAbs.restrict_apply i σ

/-- Base change on Galois modules of points along a prolongation. -/
def galPtsRes : G.galPts.res (GalAbs.restrict i) ⟶ (G.bc (algebraMap K L)).galPts :=
  CRep.Hom.ofAdd (G.mapPts i) (mapPts_galRestrict i G) continuous_of_discreteTopology

lemma galPtsEquiv_galPtsRes (x : G.galPts) :
    (G.bc (algebraMap K L)).galPtsEquiv (G.galPtsRes i x) = G.mapPts i (G.galPtsEquiv x) :=
  rfl

lemma galPtsRes_injective : Function.Injective (G.galPtsRes i) :=
  G.mapPts_injective i

lemma galPtsRes_galPoint (x : G.pts K) :
    G.galPtsRes i (G.galPoint x) =
      (G.bc (algebraMap K L)).galPoint (G.extend K L x) :=
  (G.mapPts_extend i x).trans (G.extend_extend x).symm

lemma galPtsRes_surjective (hi : Function.Surjective i) :
    Function.Surjective (G.galPtsRes i) := by
  let e := AlgEquiv.ofBijective i ⟨i.injective, hi⟩
  have he : i.comp e.symm.toAlgHom = AlgHom.id K _ := AlgHom.ext e.apply_symm_apply
  change Function.Surjective (G.mapPts i)
  intro x
  exact ⟨G.mapPts e.symm.toAlgHom x, by rw [G.mapPts_mapPts, he, G.mapPts_id]⟩

lemma galPtsRes_natural (u : G ⟶ H) :
    u.onGalPts.res (GalAbs.restrict i) ≫ H.galPtsRes i =
      G.galPtsRes i ≫ (u.bc (algebraMap K L)).onGalPts :=
  CRep.hom_ext <| fun _ => (u.onPts_mapPts i _).symm

lemma galPtsRes_natural_apply (u : G ⟶ H) (x : G.galPts) :
    H.galPtsRes i (u.onGalPts x) =
      (u.bc (algebraMap K L)).onGalPts (G.galPtsRes i x) :=
  (u.onPts_mapPts i _).symm

end Res

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
