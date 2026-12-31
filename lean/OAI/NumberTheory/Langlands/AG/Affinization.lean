module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.Space.Gamma

/-!
# Affinizations, maps universal into affines
-/

@[expose] public section

noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A : CommAlgCat.{0} k}

namespace QC.Sec

lemma pullAlgHom_bijective_of_isIso (f : X ⟶ Y) [IsIso f] : Bijective (pullAlgHom f) := by
  have hi (x : (unit X).Sec) : pullAlgHom f (pullAlgHom (inv f) x) = x := by
    rw [← AlgHom.comp_apply, ← pullAlgHom_comp, IsIso.hom_inv_id, pullAlgHom_id]
    rfl
  have hj (y : (unit Y).Sec) : pullAlgHom (inv f) (pullAlgHom f y) = y := by
    rw [← AlgHom.comp_apply, ← pullAlgHom_comp, IsIso.inv_hom_id, pullAlgHom_id]
    rfl
  exact ⟨LeftInverse.injective hj, fun x => ⟨_, hi x⟩⟩

end QC.Sec

lemma Space.bijective_readFunctions_id (A : CommAlgCat.{0} k) :
    Bijective (readFunctions (𝟙 (Spec A))) := by
  have hi : LeftInverse (Sec.evalAlgHom (X := Spec A) (𝟙 _)) (readFunctions (𝟙 (Spec A))) :=
    fun _ => rfl
  refine ⟨hi.injective, fun s => ⟨s.eval (𝟙 _), Sec.ext fun B x => ?_⟩⟩
  exact s.naturality_unit (x : A ⟶ B) (x := 𝟙 _) rfl

/-- A map into an affine identifying functions. -/
structure IsAffinization (f : X ⟶ Y) : Prop where
  isAffine : IsAffine Y
  bijective : Bijective (Sec.pullAlgHom f)

lemma isAffinization_spec (f : X ⟶ Spec A) :
    IsAffinization f ↔ Bijective (readFunctions f) := by
  let e := bijective_readFunctions_id A
  refine ⟨fun h => h.bijective.comp e, fun h => ⟨.spec A, ?_⟩⟩
  exact (e.of_comp_iff _).mp h

lemma IsAffine.small_sections (h : IsAffine X) : Small.{0} (unit X).Sec := by
  obtain ⟨A, ⟨e⟩⟩ := h
  have he : Bijective (readFunctions e.inv) :=
    (Sec.pullAlgHom_bijective_of_isIso e.inv).comp (bijective_readFunctions_id A)
  exact small_of_surjective he.surjective

lemma Space.isAffinization_toGamma (X : Space k) [Small.{0} (unit X).Sec] :
    IsAffinization X.toGamma :=
  (isAffinization_spec _).mpr X.gammaAlg_bijective

namespace IsAffinization

variable {f : X ⟶ Y}

lemma small_sections (hf : IsAffinization f) : Small.{0} (unit X).Sec :=
  letI := hf.isAffine.small_sections
  small_of_surjective hf.bijective.surjective

lemma comp (hf : IsAffinization f) {g : Y ⟶ Z} (hg : IsAffinization g) :
    IsAffinization (f ≫ g) :=
  ⟨hg.isAffine, hf.bijective.comp hg.bijective⟩

lemma of_comp (hf : IsAffinization f) {g : Y ⟶ Z} (h : IsAffinization (f ≫ g)) :
    IsAffinization g :=
  ⟨h.isAffine, (hf.bijective.of_comp_iff' _).mp h.bijective⟩

lemma bijective_comp (hf : IsAffinization f) (hZ : IsAffine Z) :
    Bijective (fun g : Y ⟶ Z => f ≫ g) := by
  obtain ⟨A, ⟨e⟩⟩ := hZ
  constructor
  · intro g g' h
    change f ≫ g = f ≫ g' at h
    apply (cancel_mono e.inv).mp
    apply injective_readFunctions
    refine AlgHom.ext fun r => hf.bijective.injective ?_
    change readFunctions (f ≫ g ≫ e.inv) r = readFunctions (f ≫ g' ≫ e.inv) r
    rw [← Category.assoc, ← Category.assoc, h]
  · intro g
    let φ := AlgEquiv.ofBijective _ hf.bijective
    let l := writeFunctions (φ.symm.toAlgHom.comp (readFunctions (g ≫ e.inv)))
    refine ⟨l ≫ e.hom, ?_⟩
    change f ≫ l ≫ e.hom = g
    rw [← Category.assoc]
    suffices h : f ≫ l = g ≫ e.inv by rw [h]; simp
    apply injective_readFunctions
    exact AlgHom.ext fun _ => φ.apply_symm_apply _

lemma isIso (hf : IsAffinization f) (hX : IsAffine X) : IsIso f := by
  obtain ⟨g, hg⟩ := (hf.bijective_comp hX).surjective (𝟙 _)
  change f ≫ g = _ at hg
  refine ⟨g, hg, (hf.bijective_comp hf.isAffine).injective ?_⟩
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

lemma iso (f : X ⟶ Y) [IsIso f] (hY : IsAffine Y) : IsAffinization f :=
  ⟨hY, Sec.pullAlgHom_bijective_of_isIso f⟩

end IsAffinization

lemma Space.isIso_toGamma_iff : IsIso X.toGamma ↔ IsAffine X :=
  ⟨fun _ => ⟨_, ⟨(asIso X.toGamma).symm⟩⟩,
   fun h => letI := h.small_sections; X.isAffinization_toGamma.isIso h⟩

lemma Space.isIso_iff_bijective_readFunctions (f : X ⟶ Spec A) (hX : IsAffine X) :
    IsIso f ↔ Bijective (readFunctions f) := by
  rw [← isAffinization_spec]
  exact ⟨fun _ => .iso f (.spec A), fun hf => hf.isIso hX⟩

end OAI.NumberTheory.Langlands.AG
