module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Lie on homomorphisms after base change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS.NatHom

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T} {G H : GS R}

lemma bcMap_lie (u : G.bc f ⟶ H.bc f) (i : S →+* T) (h : i.comp f = g)
    (x : (G.bc f).Lie) :
    (u.bcMap i h).lie (G.lieMap i h x) = H.lieMap i h (u.lie x) := by
  subst g
  exact u.lie_baseChange i x

section
variable [Algebra R S] [Algebra R T]

@[simp] lemma baseChange_lie (u : G ⟶ H) :
    (u.baseChange S).lie = u.lieOver S := rfl

lemma mapOver_lie (u : G.HomOver H S) (i : S →ₐ[R] T) (x : G.LieOver S) :
    (u.mapOver i).lie (G.lieMapOver i x) = H.lieMapOver i (u.lie x) :=
  u.bcMap_lie _ i.comp_algebraMap x

lemma extendOver_lie (u : G.HomOver H S) [Algebra S T] [IsScalarTower R S T]
    (x : G.LieOver S) :
    (u.extendOver T).lie (G.lieExtendOver S T x) = H.lieExtendOver S T (u.lie x) :=
  u.mapOver_lie (IsScalarTower.toAlgHom R S T) x

lemma gal_lie_smul (u : G.HomOver H S) (σ : S ≃ₐ[R] S) (x : G.LieOver S) :
    (u.gal σ).lie (σ • x) = σ • (u.lie x) :=
  u.mapOver_lie σ.toAlgHom x

lemma gal_lie (u : G.HomOver H S) (σ : S ≃ₐ[R] S) (x : G.LieOver S) :
    (u.gal σ).lie x = σ • u.lie (σ⁻¹ • x) := by
  rw [← gal_lie_smul, smul_inv_smul]

end

variable [G.IsSmooth] [H.IsSmooth] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Finite κ]

lemma bcMap_lie_matrix (u : G.bc f ⟶ H.bc f) (i : S →+* T) (h : i.comp f = g)
    (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisBC g b) (H.lieBasisBC g c) (u.bcMap i h).lie =
      (LinearMap.toMatrix (G.lieBasisBC f b) (H.lieBasisBC f c) u.lie).map i := by
  ext
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    lieBasisBC_apply, lieBasisBC_apply,
    ← lieMap_lieBaseChange G i h, bcMap_lie, lieBasisBC_repr_lieMap]

variable [Algebra R S] [Algebra R T]

lemma mapOver_lie_matrix (u : G.HomOver H S) (i : S →ₐ[R] T)
    (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisOver T b) (H.lieBasisOver T c) (u.mapOver i).lie =
      (LinearMap.toMatrix (G.lieBasisOver S b) (H.lieBasisOver S c) u.lie).map i :=
  u.bcMap_lie_matrix _ i.comp_algebraMap b c

lemma extendOver_lie_matrix (u : G.HomOver H S) [Algebra S T] [IsScalarTower R S T]
    (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisOver T b) (H.lieBasisOver T c) (u.extendOver T).lie =
      (LinearMap.toMatrix (G.lieBasisOver S b) (H.lieBasisOver S c) u.lie).map
        (algebraMap S T) :=
  u.mapOver_lie_matrix (IsScalarTower.toAlgHom R S T) b c

lemma gal_lie_matrix (u : G.HomOver H S) (σ : S ≃ₐ[R] S)
    (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisOver S b) (H.lieBasisOver S c) (u.gal σ).lie =
      (LinearMap.toMatrix (G.lieBasisOver S b) (H.lieBasisOver S c) u.lie).map σ :=
  u.mapOver_lie_matrix σ.toAlgHom b c

end BSD.Common.GS.NatHom

end OAI.NumberTheory.BirchSwinnertonDyer
