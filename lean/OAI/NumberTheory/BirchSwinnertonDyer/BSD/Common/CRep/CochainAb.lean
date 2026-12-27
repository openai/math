module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ForgetAb
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Comparing group cochains when forgetting coefficients to ℤ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.HomologicalComplex HomologicalComplex _root_.CategoryTheory CategoryTheory Limits SharedCat

variable (R : Type) [CommRing R]

/-- Forget to ℤ-module complexes. -/
abbrev forgetComplex :=
  (forgetAb.{0} R).mapHomologicalComplex (ComplexShape.up ℤ)

variable {R}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : CRep R G)

/-- Cochains with forgotten coefficients. -/
def cochainsAb : M.ab.cochains ⟶ (forgetComplex R).obj M.cochains :=
  Nonneg.mkHom cochains_isZero_neg (fun _ => 𝟙 _) (fun n => by
    change 𝟙 _ ≫ (forgetAb R).map (M.cochains.d n ↑(n+1)) = M.ab.cochains.d n ↑(n+1) ≫ 𝟙 _
    erw [cochains_d, cochains_d]
    rfl)
lemma iso_forget_of_nonneg
    {A : CochainComplex (ModuleCat.{0} ℤ) ℤ} {B : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : A ⟶ (forgetComplex R).obj B)
    (ha : ∀ {i}, i < 0 → IsZero (A.X i)) (hb : ∀ {i}, i < 0 → IsZero (B.X i))
    (hf : ∀ n : ℕ, IsIso (f.f n)) : IsIso f := by
  have hi (i) : IsIso (f.f i) := by
    cases i with
    | ofNat n => exact hf n
    | negSucc n =>
      exact (ha (by omega)).isIso ((forgetAb R).map_isZero (hb (by omega))) _
  exact f.isIso_of_components

instance : IsIso M.cochainsAb :=
  iso_forget_of_nonneg _ cochains_isZero_neg cochains_isZero_neg
    (fun _ => inferInstanceAs (IsIso (𝟙 _)))

@[reassoc] lemma cochainsAb_naturality {M N : CRep R G} (f : M ⟶ N) :
    f.ab.cochains ≫ N.cochainsAb =
      M.cochainsAb ≫ (forgetComplex R).map f.cochains :=
  Nonneg.hom_ext cochains_isZero_neg fun _ => rfl

@[reassoc] lemma cochainsAb_rest {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (φ : G' →ₜ* G) :
    M.ab.rest φ ≫ (M.res φ).cochainsAb =
      M.cochainsAb ≫ (forgetComplex R).map (M.rest φ) :=
  Nonneg.hom_ext cochains_isZero_neg fun _ => rfl

section
variable {A A' : CochainComplex (ModuleCat.{0} ℤ) ℤ} {B B' : CochainComplex (ModuleCat.{0} R) ℤ}
  (f : A ⟶ (forgetComplex R).obj B) (f' : A' ⟶ (forgetComplex R).obj B')
  [IsIso f] [IsIso f'] (i : ℤ)

/-- Cohomology after forgetting. -/
def forgetHIso : A.homology i ≅ (forgetAb R).obj (B.homology i) :=
  homologyMapIso (asIso f) i ≪≫ B.mapHomologyIso (forgetAb R) i

lemma forgetHIso_naturality (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ f' = f ≫ (forgetComplex R).map b) :
    homologyMap a i ≫ (forgetHIso f' i).hom =
      (forgetHIso f i).hom ≫ (forgetAb R).map (homologyMap b i) := by
  change _ ≫ homologyMap f' i ≫ _ = (homologyMap f i ≫ _) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp,
    Category.assoc, mapHomologyIso_hom_naturality, Category.assoc]

end

/-- Group cohomology after forgetting. -/
def HAb (i : ℤ) : M.ab.H i ≅ (forgetAb R).obj (M.H i) :=
  forgetHIso M.cochainsAb i

@[reassoc] lemma HAb_naturality {M N : CRep R G} (f : M ⟶ N) (i : ℤ) :
    f.ab.H i ≫ (N.HAb i).hom = (M.HAb i).hom ≫ (forgetAb R).map (f.H i) :=
  forgetHIso_naturality _ _ i _ _ (cochainsAb_naturality f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
