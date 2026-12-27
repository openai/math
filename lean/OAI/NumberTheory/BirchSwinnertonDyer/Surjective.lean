module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Lifting subobjects and short exact sequences through Serre quotients
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Functor
open _root_.CategoryTheory _root_.CategoryTheory.Functor

open Limits Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {X Y : C}

/-- Any subobject of the image of an object is the image of a subobject.
For an exact essentially surjective functor this is equivalent to representability of
all maps between images by fractions. -/
def SubobjectSurjective (F : C ⥤ D) : Prop :=
  ∀ X : C, Function.Surjective (fmap (X := X) F)

namespace SubobjectSurjective

variable {F : C ⥤ D}

omit [Abelian C] in
lemma comp {G : D ⥤ E} [G.PreservesEpimorphisms]
    (h : F.SubobjectSurjective) (h' : G.SubobjectSurjective) :
    (F ⋙ G).SubobjectSurjective := by
  intro X S
  obtain ⟨T, rfl⟩ := h' (F.obj X) S
  obtain ⟨S, rfl⟩ := h X T
  exact ⟨S, fmap_comp ..⟩

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma extend {S T : ShortComplex D} (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S.X₁ ≅ T.X₁) (b : S.X₂ ≅ T.X₂) (w : a.hom ≫ T.f = S.f ≫ b.hom) :
    ∃ c : S.X₃ ≅ T.X₃, b.hom ≫ T.g = S.g ≫ c.hom := by
  have := hS.epi_g
  have := hT.epi_g
  have w' : a.inv ≫ S.f = T.f ≫ b.inv := by
    rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← Category.assoc, w]
    simp
  let h := hS.exact.desc (b.hom ≫ T.g) (by rw [← Category.assoc, ← w]; simp)
  let i := hT.exact.desc (b.inv ≫ S.g) (by rw [← Category.assoc, ← w']; simp)
  have hh : S.g ≫ h = b.hom ≫ T.g := hS.exact.g_desc _ _
  have hi : T.g ≫ i = b.inv ≫ S.g := hT.exact.g_desc _ _
  refine ⟨⟨h, i, ?_, ?_⟩, hh.symm⟩
  · rw [← cancel_epi S.g, ← Category.assoc, hh, Category.assoc, hi]
    simp
  · rw [← cancel_epi T.g, ← Category.assoc, hi, Category.assoc, hh]
    simp

omit [Abelian C] [PreservesFiniteColimits F] in
lemma of_mono (h : F.SubobjectSurjective) {A : D}
    (f : A ⟶ F.obj X) [Mono f] :
    ∃ (S : Subobject X) (e : F.obj S ≅ A), e.hom ≫ f = F.map S.arrow := by
  obtain ⟨S, hS⟩ := h X (Subobject.mk f)
  rw [fmap_eq_mk] at hS
  exact ⟨S, isoOfMkEqMk _ _ hS, ofMkLEMk_comp hS.le⟩

/-- Lifting a short exact sequence up to isomorphism, fixing a lift of the middle. -/
lemma exists_subobject_shortExact (h : F.SubobjectSurjective)
    {T : ShortComplex D} (hT : T.ShortExact) (b : F.obj X ≅ T.X₂) :
    ∃ (S : Subobject X) (a : F.obj S ≅ T.X₁) (c : F.obj S.quot ≅ T.X₃),
      a.hom ≫ T.f = F.map S.arrow ≫ b.hom ∧
      b.hom ≫ T.g = F.map S.proj ≫ c.hom := by
  have := hT.mono_f
  obtain ⟨S, a, ha⟩ := h.of_mono (T.f ≫ b.inv)
  have w : a.hom ≫ T.f = F.map S.arrow ≫ b.hom := by rw [← ha]; simp
  obtain ⟨c, hc⟩ := extend ((ShortComplex.ShortExact.mk'
    (ShortComplex.exact_cokernel S.arrow)
    (inferInstanceAs (Mono S.arrow)) (inferInstanceAs (Epi S.proj))).map_of_exact F)
    hT a b w
  exact ⟨S, a, c, w, hc⟩

lemma exists_shortExact (h : F.SubobjectSurjective) [F.EssSurj]
    {T : ShortComplex D} (hT : T.ShortExact) :
    ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (S.map F ≅ T) := by
  obtain ⟨S, a, c, wa, wc⟩ := h.exists_subobject_shortExact hT (F.objObjPreimageIso T.X₂)
  exact ⟨_, ShortComplex.ShortExact.mk'
    (ShortComplex.exact_cokernel S.arrow)
    (inferInstanceAs (Mono S.arrow)) (inferInstanceAs (Epi S.proj)),
    ⟨ShortComplex.isoMk a (F.objObjPreimageIso T.X₂) c wa wc⟩⟩

omit [PreservesFiniteColimits F] in
lemma exists_graph (h : F.SubobjectSurjective) (f : F.obj X ⟶ F.obj Y) :
    ∃ S : Subobject (X ⊞ Y), IsIso (F.map (S.arrow ≫ biprod.fst)) ∧
      F.map (S.arrow ≫ biprod.fst) ≫ f = F.map (S.arrow ≫ biprod.snd) := by
  let g : F.obj X ⟶ F.obj (X ⊞ Y) := F.map biprod.inl + f ≫ F.map biprod.inr
  have h₁ : g ≫ F.map biprod.fst = 𝟙 _ := by simp [g, ← F.map_comp]
  have h₂ : g ≫ F.map biprod.snd = f := by simp [g, ← F.map_comp]
  have := mono_of_mono_fac h₁
  obtain ⟨S, a, ha⟩ := h.of_mono g
  refine ⟨S, ?_⟩
  rw [F.map_comp, F.map_comp, ← ha, Category.assoc, h₁, Category.comp_id,
    Category.assoc, h₂]
  exact ⟨inferInstance, rfl⟩

omit [PreservesFiniteColimits F] in
lemma exists_roof (h : F.SubobjectSurjective) (f : F.obj X ⟶ F.obj Y) :
    ∃ (Z : C) (s : Z ⟶ X) (g : Z ⟶ Y), IsIso (F.map s) ∧ F.map s ≫ f = F.map g := by
  obtain ⟨_, h'⟩ := h.exists_graph f
  exact ⟨_, _, _, h'⟩

omit [PreservesFiniteColimits F] in
lemma full (h : F.SubobjectSurjective) [F.ReflectsIsomorphisms] : F.Full where
  map_surjective f := by
    obtain ⟨Z, s, g, hs, hsg⟩ := h.exists_roof f
    have : IsIso s := isIso_of_reflects_iso s F
    exact ⟨CategoryTheory.inv s ≫ g, by rw [F.map_comp, ← hsg, ← Category.assoc, ← F.map_comp]; simp⟩

omit [PreservesFiniteLimits F] in
lemma of_exists_roof [F.EssSurj]
    (h : ∀ {X Y : C} (f : F.obj X ⟶ F.obj Y),
      ∃ (Z : C) (s : Z ⟶ X) (g : Z ⟶ Y), IsIso (F.map s) ∧ F.map s ≫ f = F.map g) :
    F.SubobjectSurjective := by
  intro X S
  obtain ⟨_, s, g, hs, hsg⟩ := h ((F.objObjPreimageIso S).hom ≫ S.arrow)
  use imageSubobject g
  rw [fmap_image, ← hsg, image_comp_epi, image_comp_epi, imageSubobject_mono, mk_arrow]

omit [PreservesFiniteColimits F] in
lemma full_of_faithful (h : F.SubobjectSurjective) [F.Faithful] : F.Full := by
  have : F.ReflectsIsomorphisms :=
    ⟨fun f _ => (isIso_iff_mono_and_epi f).mpr
      ⟨F.mono_of_mono_map inferInstance, F.epi_of_epi_map inferInstance⟩⟩
  exact h.full

omit [PreservesFiniteLimits F] in
lemma of_isLocalization (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.IsLocalization W] : F.SubobjectSurjective := by
  have := Localization.essSurj F W
  apply of_exists_roof
  intro _ _ f
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction F W f
  exact ⟨_, φ.s, φ.f, Localization.inverts F W _ φ.hs, φ.map_s_comp_map _ _⟩

end SubobjectSurjective

namespace SubobjectSurjective

omit [Abelian C] in
lemma of_comp (F : C ⥤ D) [F.EssSurj] {G : D ⥤ E} [G.PreservesEpimorphisms]
    (h : (F ⋙ G).SubobjectSurjective) : G.SubobjectSurjective := by
  intro Y S
  let e := F.objObjPreimageIso Y
  obtain ⟨T, hT⟩ := h (F.objPreimage Y) (S.pull (G.map e.hom))
  rw [fmap_comp] at hT
  refine ⟨(T.fmap F).push e.hom, ?_⟩
  rw [fmap_push, hT]
  exact push_pull_of_epi (G.map e.hom) S

omit [Abelian C] in
lemma of_iso {F G : C ⥤ D} (h : F.SubobjectSurjective) (e : F ≅ G) :
    G.SubobjectSurjective := by
  intro X S
  obtain ⟨T, hT⟩ := h X (S.pull (e.hom.app X))
  exact ⟨T, by rw [← push_fmap_of_natTrans e.hom, hT, push_pull_of_epi]⟩

end SubobjectSurjective

end CategoryTheory.Functor

namespace BSD.SharedCat.Serre

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma faithful_of_detects_zero (h : ∀ X, IsZero (F.obj X) → IsZero X) : F.Faithful where
  map_injective {X Y f g} e := by
    have := F.additive_of_preserves_binary_products
    let i := image.ι (f - g)
    have hi : F.map i = 0 := by
      rw [← cancel_epi (F.map (factorThruImage (f - g))), ← F.map_comp, comp_zero]
      simp [i, e]
    have hz : IsZero (F.obj (image (f - g))) := (IsZero.iff_id_eq_zero _).mpr
      ((cancel_mono (F.map i)).mp (by rw [hi]; simp))
    exact sub_eq_zero.mp ((image.fac (f - g)).symm.trans (by
      rw [(h _ hz).eq_of_src (image.ι _) 0, comp_zero]))

variable (P : ObjectProperty C) [P.IsSerreClass]

local notation "W" => P.isoModSerre
local notation "Q" => P.isoModSerre.Q

open Localization.Construction ObjectProperty.SerreClassLocalization

lemma subobjectSurjective : (Q).SubobjectSurjective :=
  .of_isLocalization W

lemma lift_faithful (hF : (W).IsInvertedBy F) (h : ∀ X, IsZero (F.obj X) → P X) :
    (lift F hF).Faithful := by
  apply faithful_of_detects_zero
  intro X
  induction X using Serre.ind with | obj X =>
    exact fun hx => (isZero_obj_iff Q P X).mpr (h X hx)

omit [PreservesFiniteLimits F] in
lemma lift_subobjectSurjective (hF : (W).IsInvertedBy F) (h : F.SubobjectSurjective) :
    (lift F hF).SubobjectSurjective := by
  apply Functor.SubobjectSurjective.of_comp Q
  rwa [fac]

lemma lift_full (hF : (W).IsInvertedBy F) (h : ∀ X, IsZero (F.obj X) → P X)
    (hs : F.SubobjectSurjective) : (lift F hF).Full := by
  have := lift_faithful F P hF h
  exact (lift_subobjectSurjective F P hF hs).full_of_faithful

/-- An exact essentially surjective functor, surjective on subobjects, presents
the Serre quotient by its kernel (and conversely for an exact presentation). -/
lemma isLocalization_iff :
    F.IsLocalization W ↔ F.EssSurj ∧ F.SubobjectSurjective ∧
      ∀ X, IsZero (F.obj X) ↔ P X := by
  constructor
  · intro _
    have := F.additive_of_preserves_binary_products
    exact ⟨Localization.essSurj F W, .of_isLocalization W, isZero_obj_iff F P⟩
  · rintro ⟨_, hs, hk⟩
    have h := inverts_of_kills P F fun X => (hk X).mpr
    have := lift_faithful F P h fun X => (hk X).mp
    have := lift_full F P h (fun X => (hk X).mp) hs
    have : (lift F h).EssSurj :=
      ⟨fun Y => ⟨(Q).obj (F.objPreimage Y), ⟨F.objObjPreimageIso Y⟩⟩⟩
    exact ⟨h, {}⟩

end BSD.SharedCat.Serre

end OAI.NumberTheory.BirchSwinnertonDyer
