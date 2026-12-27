module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import Mathlib.Algebra.Homology.Linear

/-!
# More functoriality of homogeneous cochains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R H G : Type} [CommRing R] [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
    {M M' : CRep R H} {ι : H →ₜ* G}

instance : (resFunctor (R := R) ι).Linear R where
  map_smul := by intros; rfl

instance [IsTopologicalGroup H] : (cochainsFunctor R H).Linear R where
  map_smul := by
    intros
    apply Nonneg.hom_ext cochains_isZero_neg
    intro; rfl

abbrev homogeneous (M : CRep R H) := M.ambient (ContinuousMonoidHom.id H)

lemma ambient_isZero_neg {i : ℤ} (hi : i < 0) : Limits.IsZero ((M.ambient ι).X i) :=
  Nonneg.isZero_neg hi

section Coeff

abbrev Hom.ambient (u : M ⟶ M') (ι : H →ₜ* G) : M.ambient ι ⟶ M'.ambient ι :=
  ambientMap (ContinuousMonoidHom.id H) u (ContinuousMap.id G) (fun _ _ => rfl)

abbrev Hom.homogeneous (u : M ⟶ M') : M.homogeneous ⟶ M'.homogeneous :=
  u.ambient _

variable (R) in
abbrev ambientFunctor (ι : H →ₜ* G) : CRep R H ⥤ CochainComplex (ModuleCat R) ℤ where
  obj M := M.ambient ι
  map u := u.ambient ι
  map_id _ := by apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl
  map_comp _ _ := by apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl

instance : (ambientFunctor R ι).Additive where
  map_add := by
    intros
    apply Nonneg.hom_ext ambient_isZero_neg
    intro; rfl

instance : (ambientFunctor R ι).Linear R where
  map_smul := by
    intros
    apply Nonneg.hom_ext ambient_isZero_neg
    intro; rfl

variable (R H) in
abbrev homogeneousFunctor := ambientFunctor R (ContinuousMonoidHom.id H)

end Coeff

section Map

variable {H' G' : Type} [Group H'] [TopologicalSpace H'] [Group G'] [TopologicalSpace G']
    {N : CRep R H'} {ι' : H' →ₜ* G'}
    (φ : H' →ₜ* H) (u : M.res φ ⟶ N)

abbrev homogeneousMap : M.homogeneous ⟶ N.homogeneous :=
  ambientMap φ u ⟨φ,φ.continuous⟩ φ.map_mul

variable (t : C(G',G)) (ht : ∀ x h, t (x * ι' h) = t x * ι (φ h))

section Comp
variable {H'' G'' : Type} [Group H''] [TopologicalSpace H''] [Group G''] [TopologicalSpace G'']
    {P : CRep R H''} {ι'' : H'' →ₜ* G''}

lemma ambientMap_comp (ψ : H'' →ₜ* H') (v : N.res ψ ⟶ P) (s : C(G'',G'))
    (hs : ∀ x h, s (x * ι'' h) = s x * ι' (ψ h)) :
    ambientMap (φ.comp ψ) (u.res ψ ≫ v) (t.comp s) (by intros; simp [hs, ht]) =
      ambientMap φ u t ht ≫ ambientMap ψ v s hs := by
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl

end Comp

variable [IsTopologicalGroup H] [IsTopologicalGroup H']

lemma map_homogeneousIso :
    map φ u ≫ N.homogeneousIso.hom = M.homogeneousIso.hom ≫ homogeneousMap φ u := by
  apply Nonneg.hom_ext cochains_isZero_neg
  intro n
  ext f : 2
  exact homogenize_map φ u f

lemma homogeneousMap_homogeneousIso_inv :
    homogeneousMap φ u ≫ N.homogeneousIso.inv = M.homogeneousIso.inv ≫ map φ u := by
  rw [← cancel_mono (N.homogeneousIso.hom), Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, map_homogeneousIso, Iso.inv_hom_id_assoc]

lemma ambientMap_ambientRes (h : ∀ x, t (ι' x) = ι (φ x)) :
    ambientMap φ u t ht ≫ N.ambientRes ι' = M.ambientRes ι ≫ map φ u := by
  unfold ambientRes
  rw [Category.assoc, ← homogeneousMap_homogeneousIso_inv, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply Nonneg.hom_ext ambient_isZero_neg
  intro n
  ext f x
  change u ((f : M.Amb ι _).1 (fun i => t (ι' (x i)))) = u ((f : M.Amb ι _).1 _)
  simp only [h]
  rfl

end Map

variable [IsTopologicalGroup H]

lemma ambientRes_naturality (u : M ⟶ M') :
    u.ambient ι ≫ M'.ambientRes ι = M.ambientRes ι ≫ u.cochains :=
  ambientMap_ambientRes _ _ _ _ (fun _ => rfl)

abbrev ambientResNat (ι : H →ₜ* G) :
    ambientFunctor R ι ⟶ cochainsFunctor R H where
  app M := M.ambientRes ι
  naturality _ _ u := ambientRes_naturality u

lemma ambientRes_id :
    M.ambientRes (ContinuousMonoidHom.id H) = M.homogeneousIso.inv := by
  rw [← Category.id_comp M.homogeneousIso.inv]
  refine congrArg (· ≫ M.homogeneousIso.inv) ?_
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl

instance : IsIso (M.ambientRes (ContinuousMonoidHom.id H)) := by
  rw [ambientRes_id]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
