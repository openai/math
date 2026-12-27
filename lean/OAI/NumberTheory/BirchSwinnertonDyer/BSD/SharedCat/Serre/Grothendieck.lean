module

public import OAI.NumberTheory.BirchSwinnertonDyer.Surjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Monad.Limits


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre
open _root_.CategoryTheory CategoryTheory Limits Localization Opposite

universe v u u'

set_option backward.isDefEq.respectTransparency false

section Coproducts

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P : ObjectProperty C} [P.IsSerreClass]

lemma isoMod_colim {J : Type v} [SmallCategory J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] [P.IsClosedUnderColimitsOfShape J]
    {F G : J ⥤ C} (f : F ⟶ G) (h : ∀ j, P.isoModSerre (f.app j)) :
    P.isoModSerre (colim.map f) := by
  constructor
  · refine P.prop_of_iso (PreservesKernel.iso colim f)
      (P.prop_colimit _ fun j => ?_)
    exact P.prop_of_iso (PreservesKernel.iso ((evaluation J C).obj j) f).symm (h j).1
  · refine P.prop_of_iso (PreservesCokernel.iso colim f)
      (P.prop_colimit _ fun j => ?_)
    exact P.prop_of_iso (PreservesCokernel.iso ((evaluation J C).obj j) f).symm (h j).2

variable (P)
variable {D : Type u'} [Category.{v} D] [Abelian D]
  (L : C ⥤ D) [L.IsLocalization P.isoModSerre]
  {I : Type v} [HasColimitsOfShape (Discrete I) C]
  [HasExactColimitsOfShape (Discrete I) C]
  [P.IsClosedUnderColimitsOfShape (Discrete I)]

include P in
omit [Abelian D] in
private lemma ext_coprod_map (F : Discrete I ⥤ C) {Y : C}
    (f g : colimit F ⟶ Y)
    (h : ∀ i, L.map (colimit.ι F i ≫ f) = L.map (colimit.ι F i ≫ g)) :
    L.map f = L.map g := by
  simp only [P.isoModSerre.map_eq_iff_precomp L] at h ⊢
  choose X s hs w using h
  let G := Discrete.functor (fun i => X ⟨i⟩)
  let t : G ⟶ F := Discrete.natTrans s
  refine ⟨_, colim.map t, isoMod_colim t hs, ?_⟩
  apply colimit.hom_ext
  intro i
  rw [colimit.ι_map_assoc, colimit.ι_map_assoc]
  exact w i

include P in
private lemma ext_coprod [L.PreservesZeroMorphisms]
    (F : Discrete I ⥤ C) {Z : D}
    (f g : L.obj (colimit F) ⟶ Z)
    (h : ∀ i, L.map (colimit.ι F i) ≫ f = L.map (colimit.ι F i) ≫ g) :
    f = g := by
  have := essSurj L P.isoModSerre
  let e := L.objObjPreimageIso Z
  obtain ⟨φ, hφ⟩ := exists_leftFraction L P.isoModSerre ((f-g) ≫ e.inv)
  have := inverts L P.isoModSerre φ.s φ.hs
  have w := φ.map_comp_map_s L (inverts L P.isoModSerre)
  rw [← hφ] at w
  have a : L.map φ.f = L.map 0 := by
    apply ext_coprod_map P L F
    intro i
    rw [comp_zero, L.map_zero, L.map_comp, ← w, Category.assoc, ← Category.assoc,
      Preadditive.comp_sub, h, sub_self, zero_comp]
  apply sub_eq_zero.mp
  rw [← cancel_mono e.inv, ← cancel_mono (L.map φ.s), w, a]
  simp

include P in
omit [Abelian D] in
private lemma desc_coprod (F : Discrete I ⥤ C) {Z : D}
    (k : ∀ i, L.obj (F.obj i) ⟶ Z) :
    ∃ f : L.obj (colimit F) ⟶ Z, ∀ i, L.map (colimit.ι F i) ≫ f = k i := by
  have := essSurj L P.isoModSerre
  let e := L.objObjPreimageIso Z
  choose φ hφ using fun i => exists_rightFraction L P.isoModSerre (k i ≫ e.inv)
  let G := Discrete.functor (fun i => (φ ⟨i⟩).X')
  let t : G ⟶ F := Discrete.natTrans fun i => (φ i).s
  let c : Cocone G := ⟨L.objPreimage Z, Discrete.natTrans fun i => (φ i).f⟩
  have wt : ∀ i, P.isoModSerre (t.app i) := fun i => (φ i).hs
  have := inverts L P.isoModSerre _ (isoMod_colim t wt)
  refine ⟨inv (L.map (colim.map t)) ≫ L.map (colimit.desc G c) ≫ e.hom, fun i => ?_⟩
  have := inverts L P.isoModSerre _ (wt i)
  rw [← cancel_epi (L.map (t.app i)), ← Category.assoc, ← L.map_comp, ← colimit.ι_map,
    L.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← L.map_comp,
    colimit.ι_desc, ← cancel_mono e.inv]
  rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.assoc, hφ]
  exact ((φ i).map_s_comp_map L _).symm

include P in
lemma preserves_coprod [L.PreservesZeroMorphisms] :
    PreservesColimitsOfShape (Discrete I) L := by
  constructor
  intro F
  choose f hf using fun s : Cocone (F ⋙ L) => desc_coprod P L F s.ι.app
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
    ⟨f, hf, fun s m hm => ?_⟩
  exact ext_coprod P L F m _ fun i => (hm i).trans (hf s i).symm

end Coproducts

/-- Any right adjoint of a localization is fully faithful. -/
lemma isIso_counit {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (W : MorphismProperty C)
    [L.IsLocalization W] (adj : L ⊣ R) :
    IsIso adj.counit := by
  have := full_whiskeringLeft L W D
  have := faithful_whiskeringLeft L W D
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have : IsIso (((adj.whiskerLeft D).counit.app (𝟭 D)).app X) := by infer_instance
  simpa using this

section

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  (P : ObjectProperty C) [P.IsSerreClass]
  [∀ I : Type v, P.IsClosedUnderColimitsOfShape (Discrete I)]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (L : C ⥤ D) [L.IsLocalization P.isoModSerre]
  [PreservesFiniteColimits L]

include P in
lemma isLeftAdjoint : L.IsLeftAdjoint := by
  have : HasColimits C := IsGrothendieckAbelian.hasColimits C
  have : ∀ I : Type v, PreservesColimitsOfShape (Discrete I) L :=
    fun _ => preserves_coprod P L
  have : PreservesColimits L := preservesColimits_of_preservesCoequalizers_and_coproducts L
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating (isSeparator_separator C) L

include P L in
lemma isGrothendieckAbelian [PreservesFiniteLimits L] : IsGrothendieckAbelian.{v} D := by
  have := isLeftAdjoint P L
  let R := L.rightAdjoint
  let adj : L ⊣ R := Adjunction.ofIsLeftAdjoint L
  have := isIso_counit P.isoModSerre adj
  have := adj.fullyFaithfulROfIsIsoCounit.full
  have := adj.fullyFaithfulROfIsIsoCounit.faithful
  let : Reflective R := .mk L adj
  have : HasColimits C := IsGrothendieckAbelian.hasColimits C
  have : HasColimits D := hasColimits_of_reflective R
  have : AB5 D := ⟨fun J _ _ => adj.hasExactColimitsOfShape J⟩
  have : HasSeparator D := by
    refine ⟨L.obj (separator C), (isSeparator_def _).mpr fun X Y f g h => R.map_injective ?_⟩
    apply (isSeparator_separator C).def
    intro k
    obtain ⟨k, rfl⟩ := (adj.homEquiv _ _).surjective k
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, h k]
  exact {}

end

section

variable {C : Type u} [Category.{v} C] [Abelian C] [WellPowered.{v} C]
  (P : ObjectProperty C) [P.IsSerreClass]

/-- Smallness of morphisms in the Gabriel quotient, via graphs. -/
lemma locallySmall : LocallySmall.{v} P.isoModSerre.Localization where
  hom_small X Y := by
    let L := P.isoModSerre.Q
    induction X using Serre.ind with | obj A =>
    induction Y using Serre.ind with | obj B =>
    choose S hS h using fun f : L.obj A ⟶ L.obj B => (subobjectSurjective P).exists_graph f
    apply small_of_injective.{v} (f := S)
    intro f g e
    have := hS f
    rw [← cancel_epi (L.map ((S f).arrow ≫ biprod.fst)), h, e, h]

/-- Some model of the Serre quotient with hom universe preserved. -/
lemma exists_localization :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (L : C ⥤ D),
      L.IsLocalization P.isoModSerre ∧ PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  have := locallySmall P
  let e := ShrinkHoms.equivalence.{v} P.isoModSerre.Localization
  exact ⟨_, _, inferInstance, P.isoModSerre.Q ⋙ e.functor,
    inferInstance, inferInstance, inferInstance⟩

end

section
open CoproductsFromFiniteFiltered

variable {C : Type u} [Category.{v} C] [Abelian C]
  (P : ObjectProperty C) [P.IsSerreClass]

lemma colimit_finite {J : Type v} [SmallCategory J] [FinCategory J]
    (F : J ⥤ C) (h : ∀ j, P (F.obj j)) : P (colimit F) := by
  let L := P.isoModSerre.Q
  have iff := ObjectProperty.SerreClassLocalization.isZero_obj_iff L P
  apply (iff _).mp
  rw [IsZero.iff_id_eq_zero]
  exact (isColimitOfPreserves L (colimit.isColimit F)).hom_ext
    fun j => ((iff _).mpr (h j)).eq_of_src _ _

/-- Closure under coproducts follows from closure under filtered colimits. -/
lemma closed_coprod [HasFilteredColimits C]
    [∀ (J : Type v) [SmallCategory J] [IsFiltered J], P.IsClosedUnderColimitsOfShape J]
    (I : Type v) : P.IsClosedUnderColimitsOfShape (Discrete I) := by
  classical
  constructor
  rintro X ⟨s⟩
  apply P.prop_of_iso
    ((liftToFinsetColimitCocone s.diag).isColimit.coconePointUniqueUpToIso s.isColimit)
  refine P.prop_colimit (liftToFinsetObj s.diag) fun t =>
    colimit_finite P (Discrete.functor (fun j : t => s.diag.obj j)) fun _ => s.prop_diag_obj _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre
