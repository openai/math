module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochain

/-!
# Functoriality of continuous cochains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R G G' K : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {M : CRep R G} {N : CRep R G'} {P : CRep R K}

section
variable (φ : G' →ₜ* G) (u : M.res φ ⟶ N)

def mapCochain (n : ℕ) : M.Cochain n →ₗ[R] N.Cochain n where
  toFun f := ⟨fun x => u (f (φ ∘ x)), by fun_prop⟩
  map_add' f g := by ext; exact u.hom.map_add _ _
  map_smul' r f := by ext; exact u.hom.map_smul _ _

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
lemma mapCochain_apply {n : ℕ} (f : M.Cochain n) (x) :
    mapCochain φ u n f x = u (f (φ ∘ x)) := rfl

lemma homogenize_map {n : ℕ} (f : M.Cochain n) :
    N.homogenize n (mapCochain φ u n f) =
      ambMap φ u ⟨φ, φ.continuous⟩ φ.map_mul n (M.homogenize n f) := by
  ext x
  rw [ambMap_apply, homogenize_apply, homogenize_apply, mapCochain_apply]
  rw [← u.comm]
  simp
  rw [show φ ∘ steps x = steps (φ ∘ x) by ext; simp [steps]]

lemma d_map {n : ℕ} (f : M.Cochain n) :
    N.d n (mapCochain φ u n f) = mapCochain φ u (n+1) (M.d n f) := by
  apply (N.homogenize (n+1)).injective
  rw [homogenize_d, homogenize_map, ambMap_comm, homogenize_map, homogenize_d]

/-- Contravariant in group, covariant in coefficients. -/
def map : M.cochains ⟶ N.cochains :=
  Nonneg.mkHom Nonneg.isZero_neg
    (fun n => ModuleCat.ofHom (mapCochain φ u n)) (by
      intro n; rw [cochains_d, cochains_d]; ext f : 2; exact d_map φ u f)

lemma map_f (n : ℕ) :
    (map φ u).f n = ModuleCat.ofHom (mapCochain φ u n) := rfl

lemma map_comp (ψ : K →ₜ* G') (v : N.res ψ ⟶ P) :
    map (φ.comp ψ) (M := M) (u.res ψ ≫ v) = map φ u ≫ map ψ v := by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro; rfl

abbrev mapH (n : ℤ) : M.H n ⟶ N.H n :=
  HomologicalComplex.homologyMap (map φ u) n

end

lemma map_id :
    map (ContinuousMonoidHom.id G) (M := M) (𝟙 M) = 𝟙 _ := by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro; rfl

/-- Restriction of cochains. -/
def rest (M : CRep R G) (φ : G' →ₜ* G) :
    M.cochains ⟶ (M.res φ).cochains := map φ (𝟙 _)

lemma rest_comp (φ : G' →ₜ* G) (ψ : K →ₜ* G') :
    M.rest (φ.comp ψ) = M.rest φ ≫ (M.res φ).rest ψ :=
  map_comp φ (𝟙 _) ψ (𝟙 _)

abbrev restH (M : CRep R G) (φ : G' →ₜ* G) (n : ℤ) :
    M.H n ⟶ (M.res φ).H n :=
  HomologicalComplex.homologyMap (M.rest φ) n

variable {M' : CRep R G}

abbrev Hom.cochains (u : M ⟶ M') : M.cochains ⟶ M'.cochains :=
  map (ContinuousMonoidHom.id G) u

abbrev Hom.H (u : M ⟶ M') (n : ℤ) : M.H n ⟶ M'.H n :=
  HomologicalComplex.homologyMap u.cochains n

lemma rest_naturality (u : M ⟶ M') (φ : G' →ₜ* G) :
    M.rest φ ≫ (u.res φ).cochains = u.cochains ≫ M'.rest φ := by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro; rfl

lemma rest_map (φ : G' →ₜ* G) (u : M.res φ ⟶ N) :
    M.rest φ ≫ u.cochains = map φ u := by
  apply Nonneg.hom_ext Nonneg.isZero_neg
  intro; rfl

variable (R G) in
abbrev cochainsFunctor : CRep R G ⥤ CochainComplex (ModuleCat R) ℤ where
  obj := cochains
  map u := u.cochains
  map_id _ := map_id
  map_comp u v :=
    map_comp (ContinuousMonoidHom.id _) u (ContinuousMonoidHom.id _) v

lemma cochains_isZero_neg {i : ℤ} (hi : i < 0) : Limits.IsZero (M.cochains.X i) :=
  Nonneg.isZero_neg hi

instance : (cochainsFunctor R G).Additive where
  map_add := by
    intros
    apply Nonneg.hom_ext cochains_isZero_neg
    intro; rfl

variable (R G) in
abbrev HFunctor (n : ℤ) : CRep R G ⥤ ModuleCat R :=
  cochainsFunctor R G ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Conversion to right-homogeneous coordinates. -/
def homogeneousIso (M : CRep R G) :
    M.cochains ≅ M.ambient (ContinuousMonoidHom.id G) where
  hom := Nonneg.mkHom Nonneg.isZero_neg
    (fun n => ModuleCat.ofHom (M.homogenize n).toLinearMap) (by
      intro n; rw [cochains_d, ambient_d]; ext f : 2
      exact (homogenize_d f).symm)
  inv := Nonneg.mkHom Nonneg.isZero_neg
    (fun n => ModuleCat.ofHom (M.homogenize n).symm.toLinearMap) (by
      intro n; rw [cochains_d, ambient_d]; ext f : 2
      apply (M.homogenize _).injective
      change M.homogenize _ (M.d n ((M.homogenize _).symm f)) =
        M.homogenize _ ((M.homogenize _).symm (M.ambD _ n f))
      rw [homogenize_d]
      simp)
  hom_inv_id := by
    apply Nonneg.hom_ext Nonneg.isZero_neg
    intro n; ext f : 2
    exact (M.homogenize _).symm_apply_apply f
  inv_hom_id := by
    apply Nonneg.hom_ext Nonneg.isZero_neg
    intro n; ext f : 2
    exact (M.homogenize _).apply_symm_apply f

def ambientRes (M : CRep R G) (ι : G →ₜ* G') :
    M.ambient ι ⟶ M.cochains :=
  ambientMap (ContinuousMonoidHom.id G) (𝟙 M) ⟨ι,ι.continuous⟩ ι.map_mul ≫
    M.homogeneousIso.inv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
