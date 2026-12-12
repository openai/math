import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
A retract or a detecting family can witness preservation of homotopy colimits by tensor products.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MorphismProperty

set_option backward.isDefEq.respectTransparency false
open Category Functor

variable {C : Type*} [Category* C] [Relative C]
  {D : Type*} [Category* D] [Relative D]
  {E : Type*} [Category* E] [Relative E]

lemma UniversalArrow.retract
    {F : C → D} {T : HoAction F} {x y : D} {a b : C}
    {f : DerivedHom x (F a)} {g : DerivedHom y (F b)}
    (hg : UniversalArrow T g)
    (i : DerivedHom x y) (r : DerivedHom y x)
    (s : DerivedHom a b) (p : DerivedHom b a)
    (ir : i ≫ r = 𝟙 _) (hp : s ≫ p = 𝟙 _)
    (hi : f ≫ T s = i ≫ g) (hr : g ≫ T p = r ≫ f) :
    UniversalArrow T f where
  exists_desc k := ⟨s ≫ hg.desc (r ≫ k), by
    rw [HoAction.comp, ← assoc, hi, assoc, hg.fac, ← assoc, ir, id_comp]⟩
  ext {z u v} e := by
    have h : p ≫ u = p ≫ v :=
      hg.ext (by rw [HoAction.comp, HoAction.comp, ← assoc, hr, assoc, e, ← assoc, ← hr, assoc])
    rw [← id_comp u, ← hp, assoc, h, ← assoc, hp, id_comp]

namespace Homotopical.KeepsColimits

lemma retract {F G : C ⥤ D} (k : Retract F G)
    (d : Homotopical F) {e : Homotopical G} (h : e.KeepsColimits) :
    d.KeepsColimits := by
  intro J _ X y f hf
  refine (h hf).retract _ _ _ _ ?_ ?_
    (mapCocone_transform d e k.i f) (mapCocone_transform e d k.r f)

  · rw [← ho_comp, ← whiskerLeft_comp, k.retract]
    exact ho_id _
  · rw [← ho_comp, ← NatTrans.comp_app, k.retract, NatTrans.id_app, ho_id]

variable {F : C ⥤ D} {G : D ⥤ E}

lemma of_section [ExtendsLeft C]
    (U : D ⥤ C) (i : U ⋙ F ≅ 𝟭 _)
    {d : Homotopical F} (h : d.KeepsColimits)
    (e : Homotopical G) (k : (d.through e).KeepsColimits) :
    e.KeepsColimits := by
  intro J _ X y f hf
  obtain ⟨z, g, hg⟩ := ExtendsLeft.cone (X ⋙ U)
  let t : DerivedHom X ((X ⋙ U) ⋙ F) := ho (whiskerLeft X i.inv)
  have : IsIso t := (WeakEq.iso (whiskerLeft X i.inv)).isIso
  have a := (h hg).pre t
  let p := a.desc f
  have : IsIso p := a.isIso_desc hf
  have : IsIso (e.map p) := HoAction.isIso e.hoAction p

  rw [← a.fac f, e.mapCocone_natural]
  refine UniversalArrow.post ?_ (e.map p)
  have b := k hg
  rw [through_mapCocone d e] at b
  have b' := b.pre (e.post t)
  rwa [mapCocone, HoAction.comp, assoc]

variable [HasCofFactorization D] [CofCategory D] [HasColimitsOfSize.{0, 0} D]
  [HasCofFactorization E] [CofCategory E]
  (detect : ∀ {x y : D} (f : x ⟶ y), WeakEq (G.map f) → WeakEq f)
include detect

lemma detect_cocone
    {e : Homotopical G} (h : e.KeepsColimits)
    {J : Type} [SmallCategory J] {X : J ⥤ D} {y : D}
    (f : DerivedHom X ((const J).obj y)) :
    IsHocolim (e.mapCocone f) ↔ IsHocolim f := by
  refine ⟨fun hf => ?_, fun hf => h hf⟩
  obtain ⟨z, g, hg⟩ := ExtendsLeft.cone X
  rw [← hg.fac f, e.mapCocone_natural] at hf
  apply (hg.iff_isIso_desc f).mpr
  refine cofibrationAxioms.reflect (fun _ : Unit => e.hoAction.functor) ?_ _
    (fun _ => ((h hg).post_iff _).mp hf)
  intro _ _ a iso
  refine detect a (CofCategory.sat _ ?_)
  rw [← e.map_ho]
  exact iso ()

lemma of_detect {e : Homotopical G} (h : e.KeepsColimits)
    (d : Homotopical F) (k : (d.through e).KeepsColimits) :
    d.KeepsColimits := by
  intro _ _ _ _ _ hf
  rw [← h.detect_cocone detect, ← through_mapCocone]
  exact k hf

end Homotopical.KeepsColimits
end

namespace TensorExport

open _root_.CategoryTheory Limits MonoidalCategory Functor
open Functor.LaxMonoidal
open Homotopical.KeepsColimits

set_option backward.isDefEq.respectTransparency false

/-! ## Transfer of tensor properties -/

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]
  (W : D ⥤ C) (e : W ⋙ F ≅ 𝟭 _)
  (J : Type*) [Category* J]

def trans (e : W ⋙ F ≅ 𝟭 _) (x : D) :
    F ⋙ tensorLeft x ≅ tensorLeft (W.obj x) ⋙ F :=
  isoWhiskerLeft F ((curriedTensor D).mapIso (e.app x).symm) ≪≫
    Monoidal.commTensorLeft F _

section Strict
variable [PreservesColimitsOfShape J F]

include F
lemma preserve_of_detect [F.ReflectsIsomorphisms] [HasColimitsOfShape J C]
    (h : ∀ x : D, PreservesColimitsOfShape J (tensorLeft x))
    (x : C) : PreservesColimitsOfShape J (tensorLeft x) := by
  have : ReflectsColimitsOfShape J F :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : PreservesColimitsOfShape J (tensorLeft x ⋙ F) :=
    preservesColimitsOfShape_of_natIso (Monoidal.commTensorLeft F x)
  exact preservesColimitsOfShape_of_reflects_of_preserves _ F

include e in
lemma preserve_of_section [PreservesColimitsOfShape J W]
    (h : ∀ y : C, PreservesColimitsOfShape J (tensorLeft y))
    (x : D) : PreservesColimitsOfShape J (tensorLeft x) := by
  have : PreservesColimitsOfShape J (F ⋙ tensorLeft x) :=
    preservesColimitsOfShape_of_natIso (trans F W e x).symm
  exact preservesColimitsOfShape_of_natIso
    ((Functor.associator W F (tensorLeft x)).symm ≪≫
      isoWhiskerRight e (tensorLeft x) ≪≫ Functor.leftUnitor _)

end Strict

variable [Relative C] [Relative D]
  (detect : ∀ {x y : C} (f : x ⟶ y), WeakEq (F.map f) → WeakEq f)

omit [Relative C] in
lemma weakEq_map_tensor {x y z w : C} (f : x ⟶ y) (g : z ⟶ w) :
    WeakEq (F.map (f ⊗ₘ g)) ↔ WeakEq (F.map f ⊗ₘ F.map g) := by
  rw [← (WeakEq.iso (μ F x z)).right, ← μ_natural]
  exact (WeakEq.iso _).left

include detect in
lemma relative_of_detect [RelativeTensor D] (d : Homotopical F) :
    RelativeTensor C where
  tensor hf hg := detect _ ((weakEq_map_tensor ..).mpr ((d hf).tensor (d hg)))

include e in
lemma relative_of_section [RelativeTensor C] (d : Homotopical F) (s : Homotopical W) :
    RelativeTensor D where
  tensor {x y z w f g} hf hg := by
    apply (WeakEq.iso (e.hom.app x ⊗ₘ e.hom.app z)).right.mp
    erw [tensorHom_comp_tensorHom, ← e.hom.naturality f, ← e.hom.naturality g,
      ← tensorHom_comp_tensorHom]
    exact ((weakEq_map_tensor F _ _).mp (d ((s hf).tensor (s hg)))).comp (WeakEq.iso _)

variable [RelativeTensor C] [RelativeTensor D] (d : Homotopical F)

include detect in
lemma continuous_of_detect [HasCofFactorization C] [CofCategory C] [HasCofFactorization D]
    [CofCategory D]
    [HasColimitsOfSize.{0, 0} C]
    [ContinuousTensor D]
    (k : d.KeepsColimits) :
    ContinuousTensor C where
  left x :=
    of_detect (G := F) (e := d) detect k (homotopical_left x)
      ((transform_iff (d.through (homotopical_left _)) _
        (Monoidal.commTensorLeft F x).hom (fun _ => WeakEq.iso _)).mp
        (Homotopical.KeepsColimits.comp k (ContinuousTensor.left _)))

include e in
lemma continuous_of_section [ExtendsLeft C] [ContinuousTensor C]
    (k : d.KeepsColimits) : ContinuousTensor D where
  left x :=
    of_section W e (d := d) k (homotopical_left x)
      ((transform_iff _ ((homotopical_left _).through d)
        (trans F W e x).hom (fun _ => WeakEq.iso _)).mpr
        (Homotopical.KeepsColimits.comp (ContinuousTensor.left _) k))

end TensorExport

end

end OAI.CategoryTheory.DG
