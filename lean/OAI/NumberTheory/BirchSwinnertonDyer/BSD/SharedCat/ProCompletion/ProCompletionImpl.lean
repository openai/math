module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.IndExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Grothendieck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Opposite


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Opposite Subobject

universe v u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C]

def Generated {G : Type*} [Category.{max u v} G] [HasFilteredColimits G]
    (y : C ⥤ G) : Prop :=
  ∀ X : G, ∃ (J : Type (max u v)) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ C), Nonempty (colimit (F ⋙ y) ≅ X)

structure Model (C : Type u) [Category.{v} C] [Abelian C] where
  G : Type (max u v + 1)
  [cat : Category.{max u v} G]
  [ab : Abelian G]
  [groth : IsGrothendieckAbelian.{max u v} G]
  y : C ⥤ G
  [full : y.Full]
  [faithful : y.Faithful]
  [left : PreservesFiniteLimits y]
  [right : PreservesFiniteColimits y]
  gen : Generated y
  compact {J : Type (max u v)} [SmallCategory J] [IsFiltered J] (F : J ⥤ G)
    {A : C} (f : y.obj A ⟶ colimit F) :
    ∃ (j : J) (k : y.obj A ⟶ F.obj j), k ≫ colimit.ι F j = f

lemma exists_model : Nonempty (Model C) := by
  exact ⟨{
    G := Ind (AsSmall.{0} C)
    y := AsSmall.equiv.functor ⋙ Ind.yoneda
    gen := fun X => ⟨_, _, inferInstance, X.presentation.F ⋙ AsSmall.down,
      ⟨(colimit.isColimit _).coconePointUniqueUpToIso X.presentationIsColimit⟩⟩
    compact := fun F _ f => Ind.factors (colimit.isColimit F) f
  }⟩

namespace Model
attribute [local instance] cat ab groth full faithful left right

variable (M : Model C)
variable {X Y : M.G} {A : C}

instance : M.y.Additive := Functor.additive_of_preserves_binary_products M.y

lemma detect (f : X ⟶ Y) (h : ∀ A (k : M.y.obj A ⟶ X), k ≫ f = 0) : f = 0 := by
  obtain ⟨J, _, _, F, ⟨e⟩⟩ := M.gen X
  rw [← cancel_epi e.hom, comp_zero]
  exact colimit.hom_ext fun i => by rw [← Category.assoc, comp_zero]; exact h _ _

/-- Finite pieces in the kernel are jointly epimorphic downstairs. -/
def DenseKer (f : M.y.obj A ⟶ X) : Prop :=
  ∀ {B : C} (g : A ⟶ B), (∀ D (k : D ⟶ A), M.y.map k ≫ f = 0 → k ≫ g = 0) → g = 0

lemma dense_post (f : M.y.obj A ⟶ X) (p : X ⟶ Y) (h : M.DenseKer f) :
    M.DenseKer (f ≫ p) := by
  intro B g hg
  exact h g fun D k hk => hg D k (by rw [← Category.assoc, hk, zero_comp])

def N : ObjectProperty M.G := fun Z => ∀ A (f : M.y.obj A ⟶ Z), M.DenseKer f

lemma null_epi (p : X ⟶ Y) [Epi p] (h : ∀ A (f : M.y.obj A ⟶ X), M.DenseKer (f ≫ p)) :
    M.N Y := by
  intro A f B g hg
  apply M.y.map_injective
  rw [M.y.map_zero, ← cancel_epi (pullback.snd p f), comp_zero]
  apply M.detect
  intro D a
  obtain ⟨b, hb⟩ := M.y.map_surjective (a ≫ pullback.snd p f)
  rw [← Category.assoc, ← hb, ← M.y.map_comp]
  suffices b ≫ g = 0 by rw [this, M.y.map_zero]
  apply h D (a ≫ pullback.fst p f)
  intro T k hk
  rw [← Category.assoc]
  apply hg
  rw [M.y.map_comp, hb, Category.assoc, Category.assoc, ← pullback.condition,
    ← Category.assoc a]
  exact hk

open scoped ZeroObject in
instance : M.N.IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, by
    intro A f B g hg
    simpa using hg A (𝟙 _) ((isZero_zero _).eq_of_tgt _ _)⟩
  prop_of_mono i _ h := by
    intro A f B g hg
    apply h A (f ≫ i) g
    intro D k hk
    exact hg D k (by rw [← cancel_mono i, Category.assoc, hk, zero_comp])
  prop_of_epi p _ h := M.null_epi p fun A f => M.dense_post f p (h A f)
  prop_X₂_of_shortExact {S} h h₁ h₃ := by
    have := h.mono_f
    intro A f B g hg
    apply h₃ A (f ≫ S.g) g
    intro D k hk
    rw [← Category.assoc] at hk
    apply h₁ D (h.exact.lift _ hk)
    intro T t ht
    rw [← Category.assoc]
    apply hg
    rw [M.y.map_comp, Category.assoc, ← h.exact.lift_f _ hk, ← Category.assoc, ht, zero_comp]

theorem closed (J : Type (max u v)) [SmallCategory J] [IsFiltered J] :
    M.N.IsClosedUnderColimitsOfShape J := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨F, hF⟩ A f
  obtain ⟨j, k, rfl⟩ := M.compact F f
  exact M.dense_post k _ (hF j A k)

section

variable [Length C] [Length.Complete C] (J : Subobject (M.y.obj A))

/-- Join of the finite subobjects in J. -/
def hull : Subobject A := ⨆ S : {S : Subobject A // S.fmap M.y ≤ J}, S.val

lemma le_hull : J ≤ (M.hull J).fmap M.y := by
  rw [le_iff_arrow_proj]
  apply M.detect
  intro B a
  obtain ⟨b, hb⟩ := M.y.map_surjective (a ≫ J.arrow)
  rw [← Category.assoc, ← hb, ← image_le_kernel_iff, kernel_proj, ← fmap_image]
  apply fmap_mono
  refine le_iSup (fun S : {S : Subobject A // S.fmap M.y ≤ J} => S.val)
    (⟨imageSubobject b, ?_⟩)
  rw [fmap_image, hb]
  exact (imageSubobject_comp_le _ _).trans_eq J.image_arrow

lemma dense_hull {B : C} (b : B ⟶ A) (hb : imageSubobject b ≤ M.hull J) :
    M.DenseKer (M.y.map b ≫ J.proj) := by
  let S : {S : Subobject A // S.fmap M.y ≤ J} → Subobject A := Subtype.val
  have hdir : Directed (· ≤ ·) S := fun i j =>
    ⟨⟨S i ⊔ S j, by rw [fmap_sup]; exact sup_le i.property j.property⟩,
      le_sup_left, le_sup_right⟩
  have : Nonempty {S : Subobject A // S.fmap M.y ≤ J} := ⟨⊥, by simp⟩
  intro D g hg
  rw [← kernel_eq_top_iff, eq_top_iff, ← pull_eq_top_iff.mpr hb, hull,
    pull_iSup_directed b hdir]
  refine iSup_le fun i => le_kernel_iff.mpr (hg _ _ ?_)
  rw [← image_le_kernel_iff, ← fmap_def, kernel_comp, kernel_proj, fmap_pull]
  exact pull_mono _ i.property

lemma null_hull :
    M.N (image (M.y.map (M.hull J).arrow ≫ J.proj)) := by
  apply M.null_epi (factorThruImage _)
  intro B f
  obtain ⟨b, rfl⟩ := M.y.map_surjective f
  intro D g hg
  apply M.dense_hull J (b ≫ (M.hull J).arrow)
    ((imageSubobject_comp_le _ _).trans_eq (M.hull J).image_arrow) g
  intro T k hk
  apply hg
  rw [← cancel_mono (image.ι _), zero_comp, Category.assoc, Category.assoc, image.fac,
    ← Category.assoc (M.y.map b), ← M.y.map_comp]
  exact hk

end

variable {D : Type (max u v + 1)} [Category.{max u v} D] [Abelian D]
  (L : M.G ⥤ D) [L.IsLocalization M.N.isoModSerre]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

omit [PreservesFiniteColimits L] in
lemma zero_iff : IsZero (L.obj X) ↔ M.N X := by
  have := L.additive_of_preserves_binary_products
  exact ObjectProperty.SerreClassLocalization.isZero_obj_iff L M.N X

lemma faithful_localized : (M.y ⋙ L).Faithful := by
  apply Serre.faithful_of_detects_zero
  intro B h
  rw [IsZero.iff_id_eq_zero]
  apply (M.zero_iff L).mp h B (𝟙 _) (𝟙 _)
  intro T k hk
  apply M.y.map_injective
  rw [Category.comp_id, M.y.map_zero]
  simpa using hk

lemma surjective_localized [Length C] [Length.Complete C] :
    (M.y ⋙ L).SubobjectSurjective := by
  have h : L.SubobjectSurjective := .of_isLocalization M.N.isoModSerre
  intro B T
  obtain ⟨J, rfl⟩ := h _ T
  refine ⟨M.hull J, ?_⟩
  apply le_antisymm _ (by rw [fmap_comp]; exact fmap_mono _ (M.le_hull J))
  have k : kernelSubobject (L.map J.proj) = J.fmap L := by rw [← fmap_kernel, kernel_proj]
  rw [fmap_def, Functor.comp_map, ← k, image_le_kernel_iff, ← L.map_comp]
  let f := M.y.map (M.hull J).arrow ≫ J.proj
  have : IsZero (L.obj (image f)) := (M.zero_iff L).mpr (M.null_hull J)
  change L.map f = 0
  rw [← image.fac f, L.map_comp, this.eq_of_src (L.map (image.ι f)) 0, comp_zero]

end Model

attribute [local instance] Model.cat Model.ab Model.groth Model.left Model.right

variable [Length C] [Length.Complete C]

lemma enlarged : ∃ (D : Type (max u v + 1)) (_ : Category.{max u v} D)
    (_ : Abelian D) (_ : IsGrothendieckAbelian.{max u v} D) (y : C ⥤ D),
    y.Full ∧ y.Faithful ∧ PreservesFiniteLimits y ∧ PreservesFiniteColimits y ∧
      y.SubobjectSurjective ∧ Generated y := by
  obtain ⟨M⟩ := exists_model (C := C)
  obtain ⟨D, _, _, L, _, _, _⟩ := Serre.exists_localization M.N
  have : ∀ I : Type (max u v), M.N.IsClosedUnderColimitsOfShape (Discrete I) :=
    @Serre.closed_coprod _ _ _ M.N _ _ (fun J _ _ => M.closed J)
  have := Serre.isGrothendieckAbelian M.N L
  have := Serre.isLeftAdjoint M.N L
  have := Localization.essSurj L M.N.isoModSerre
  have := M.faithful_localized L
  have h := M.surjective_localized L
  refine ⟨D, _, _, inferInstance, M.y ⋙ L, h.full_of_faithful, this,
    inferInstance, inferInstance, h, fun X => ?_⟩
  obtain ⟨J, _, _, F, ⟨e⟩⟩ := M.gen (L.objPreimage X)
  exact ⟨J, _, inferInstance, F, ⟨(preservesColimitIso L (F ⋙ M.y)).symm ≪≫
    L.mapIso e ≪≫ L.objObjPreimageIso X⟩⟩

variable (C) in
/-- Existence for gap-complete length categories. -/
public theorem nonempty : Nonempty (ProCompletion C) := by
  obtain ⟨D, _, _, _, y, _, _, _, _, h, gen⟩ := enlarged (C := Cᵒᵖ)
  have : HasColimits D := IsGrothendieckAbelian.hasColimits D
  have := preservesFiniteLimits_rightOp y
  have := preservesFiniteColimits_rightOp y
  have k : y.rightOp.SubobjectSurjective := by
    intro X T
    obtain ⟨S, hS⟩ := h (op X) T.unopp
    exact ⟨S.unopp, by rw [← opp_fmap_rightOp, hS, opp_unopp]⟩
  refine ⟨{
    D := Dᵒᵖ
    i := y.rightOp
    subIso := fun X => {
      toEquiv := Equiv.ofBijective _ ⟨fmap_injective y.rightOp, k X⟩
      map_rel_iff' := fmap_le_fmap_iff y.rightOp _ _
    }
    subIso_apply := fun _ _ => rfl
    presentation := fun X => ?_
  }⟩
  obtain ⟨J, _, _, F, ⟨e⟩⟩ := gen X.unop
  exact ⟨Jᵒᵖ, _, inferInstance, F.leftOp, ⟨e.op ≪≫ (limitOpIsoOpColimit _).symm⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion
