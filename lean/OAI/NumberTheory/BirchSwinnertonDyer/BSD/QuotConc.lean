module
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Regular cuts and sections
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter


namespace BSD.SharedCat.QSlot
open P2
variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {X Y : Sh I T C} {ps : List (Cut T)} {p : Cut T} {d : T}

lemma Reg.sections (hp : Reg X p) : Reg (Γ X) p :=
  hp.map _

lemma Regular.push
    {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {X : Sh I T C} {ps : List (Cut T)}
    (h : Regular X ps) (F : C ⥤ D) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : Regular ((Sh.push F).obj X) ps := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight (Chart I) C D).obj F) := by
    constructor; intro J _ _; infer_instance
  exact h.map _


theorem Γmap_π_kills (X : Sh I T C) (ps : List (Cut T)) (d : T) :
    Kills (Γ X) ps ((Γmap (π X ps)).app d) := by
  intro p hp
  change (sections I C).map _ ≫ (sections I C).map _ = 0
  rw [← Functor.map_comp, π_kills X ps d p hp, Functor.map_zero]

variable [LinearOrder I]

lemma Reg.exact_sections (h : Reg X p) (d : T) :
    ExactPair (inc (Γ X) p d) ((Γmap (π X [p])).app d) :=
  h.ses.exact_Γ d

lemma Reg.ses_sections_of_one (h : Reg X p)
    (h₁ : IsZero (((RΓ X).obj (d - p)).homology 1)) :
    IsSES (inc (Γ X) p d) ((Γmap (π X [p])).app d) :=
  h.ses.ses_Γ_of_one h₁

lemma Reg.ses_sections (h : Reg X p) (hc : Concentrated X (d - p)) :
    IsSES (inc (Γ X) p d) ((Γmap (π X [p])).app d) :=
  h.ses_sections_of_one (hc.isZero 1 one_ne_zero)

lemma Reg.mono_sections (h : Reg X p) (hz : IsZero ((Γ X).obj (d - p))) :
    Mono ((Γmap (π X [p])).app d) :=
  (h.exact_sections d).mono_iff.mpr (hz.eq_of_src _ _)


lemma Reg.iso_sections (h : Reg X p) (hz : IsZero ((Γ X).obj (d - p)))
    (h₁ : IsZero (((RΓ X).obj (d - p)).homology 1)) :
    IsIso ((Γmap (π X [p])).app d) :=
  (h.ses_sections_of_one h₁).isIso_g_iff.mpr hz

lemma Reg.concentrated (h : Reg X p) (hc : Concentrated X d)
    (hc' : Concentrated X (d - p)) : Concentrated (QSlot X [p]) d :=
  h.ses.conc_right hc' hc

lemma Regular.concentrated (h : Regular X ps) (hc : Corners ps d (Concentrated X)) :
    Concentrated (QSlot X ps) d := by
  induction ps generalizing d with
  | nil => exact hc.self
  | cons p ps ih =>
    rw [Corners.cons] at hc
    exact h.head.concentrated (ih h.tail hc.1) (ih h.tail hc.2)

private lemma comp_π
    {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] [LinearOrder I]
    (X : Sh I T C) (ps : List (Cut T)) (p : Cut T) :
    π X (p :: ps) = π X ps ≫ π (QSlot X ps) [p] := by
  change _ = π X ps ≫ 𝟙 _ ≫ singleπ _ _
  rw [Category.id_comp]
  rfl


set_option backward.isDefEq.respectTransparency false in
lemma Regular.isProjection (h : Regular X ps) (hc : Corners ps d (Concentrated X)) :
    IsProjection (Γ X) ps ((Γmap (π X ps)).app d) := by
  induction ps generalizing d with
  | nil =>
    change IsProjection (Γ X) [] ((Γmap (𝟙 X)).app d)
    rw [Γmap_id]
    exact isQuotient_nil _ _
  | cons p ps ih =>
    rw [Corners.cons] at hc
    refine ⟨Γmap_π_kills _ _ _,?_,?_⟩
    · rw [comp_π, Γmap_comp, NatTrans.comp_app]
      have := (ih h.tail hc.1).epi
      have := (h.head.ses_sections (h.tail.concentrated hc.2)).epi
      infer_instance
    · intro B g hg
      obtain ⟨g',hg'⟩ := (ih h.tail hc.1).factors g (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      have hz : inc (Γ (QSlot X ps)) p d ≫ g' = 0 := by
        have := (ih h.tail hc.2).epi
        unfold inc
        rw [← cancel_epi ((Γmap (π X ps)).app (d - p)), ← NatTrans.naturality_assoc,
          hg', comp_zero]
        exact hg _ List.mem_cons_self
      have hs := h.head.ses_sections (h.tail.concentrated hc.2)
      refine ⟨hs.desc g' hz,?_⟩
      rw [comp_π, Γmap_comp, NatTrans.comp_app, Category.assoc, hs.g_desc, hg']


omit [LinearOrder I] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.corners_high (ps : List (Cut T))
    {P : T → Prop} (h : ∀ᶠ d in r.high, P d) :
    ∀ᶠ d in r.high, Corners ps d P := by
  induction ps with
  | nil => simpa
  | cons p ps ih =>
    filter_upwards [ih,(r.high_shift (-p.1)).eventually ih] with d h k
    rw [Corners.cons, sub_eq_add_neg]
    exact ⟨h,k⟩

theorem Regular.concentratedHigh (h : Regular X ps)
    (hc : r.ConcentratedHigh (RΓ X)) :
    r.ConcentratedHigh (RΓ (QSlot X ps)) :=
  (RayData.corners_high ps (P := Concentrated X) hc).mono (fun _ => h.concentrated)

theorem Regular.isProjection_high (h : Regular X ps)
    (hc : r.ConcentratedHigh (RΓ X)) :
    ∀ᶠ d in r.high, IsProjection (Γ X) ps ((Γmap (π X ps)).app d) :=
  (RayData.corners_high ps (P := Concentrated X) hc).mono (fun _ => h.isProjection)

theorem Regular.epi_high (h : Regular X ps)
    (hc : r.ConcentratedHigh (RΓ X)) :
    ∀ᶠ d in r.high, Epi ((Γmap (π X ps)).app d) :=
  (h.isProjection_high hc).mono (fun _ => IsProjection.epi)

end BSD.SharedCat.QSlot
namespace BSD.P2.RayData

open SharedCat

variable {J : Type*} [Category* J]
variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {X Y : Sh I T C} {ps : List (Cut T)} {p : Cut T} {d : T}

set_option backward.isDefEq.respectTransparency false in
lemma iso_lim
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {X : J ⥤ C} {F G : C ⥤ D} (a : F ⟶ G) (h : ∀ j, IsIso (a.app (X.obj j)))
    [PreservesLimit X F] [PreservesLimit X G]
    {s : Cone X} (hs : IsLimit s) : IsIso (a.app s.pt) := by
  let e : X ⋙ F ≅ X ⋙ G := NatIso.ofComponents (fun j => asIso (a.app (X.obj j)))
    (fun f => a.naturality (X.map f))
  let A := (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves F hs)
  let B := isLimitOfPreserves G hs
  rw [show a.app s.pt = (A.conePointUniqueUpToIso B).hom by
    apply B.hom_ext
    intro j
    rw [IsLimit.conePointUniqueUpToIso_hom_comp]
    exact (a.naturality (s.π.app j)).symm]
  exact (A.conePointUniqueUpToIso B).isIso_hom


set_option backward.isDefEq.respectTransparency false in
lemma iso_colim
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {X : J ⥤ C} {F G : C ⥤ D} (a : F ⟶ G) (h : ∀ j, IsIso (a.app (X.obj j)))
    [PreservesColimit X F] [PreservesColimit X G]
    {s : Cocone X} (hs : IsColimit s) : IsIso (a.app s.pt) := by
  let e : X ⋙ F ≅ X ⋙ G := NatIso.ofComponents (fun j => asIso (a.app (X.obj j)))
    (fun f => a.naturality (X.map f))
  let A := isColimitOfPreserves F hs
  let B := (IsColimit.precomposeHomEquiv e _).symm (isColimitOfPreserves G hs)
  rw [show a.app s.pt = (A.coconePointUniqueUpToIso B).hom by
    apply A.hom_ext
    intro j
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact a.naturality (s.ι.app j)]
  exact (A.coconePointUniqueUpToIso B).isIso_hom

variable {L : J ⥤ Sh I T C}

lemma IsWeak.isLimit
    {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T} {L : J ⥤ Sh I T C}
    [HasLimitsOfShape J C] {s : Cone L}
    (hs : IsLimit s) (h : ∀ j, r.IsWeak (L.obj j)) : r.IsWeak s.pt where
  invert d c i b hb w :=
    iso_lim (Functor.whiskerRight ((evaluation T (Chart I ⥤ C)).map _) ((evaluation _ _).obj c))
      (fun j => (h j).invert d c i b hb w) hs

lemma IsWeak.isColimit
    {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T} {L : J ⥤ Sh I T C}
    [HasColimitsOfShape J C] {s : Cocone L}
    (hs : IsColimit s) (h : ∀ j, r.IsWeak (L.obj j)) : r.IsWeak s.pt where
  invert d c i b hb w :=
    iso_colim (Functor.whiskerRight ((evaluation T (Chart I ⥤ C)).map _) ((evaluation _ _).obj c))
      (fun j => (h j).invert d c i b hb w) hs


section
variable [HasColimitsOfShape (Cut W) C]

instance [HasLimitsOfShape J C]
    [PreservesLimitsOfShape J (colim (J := Cut W) (C := C))] (d c) :
    PreservesLimitsOfShape J (r.locChartFunctor C d c) := by
  unfold locChartFunctor
  rw [show flipFunctor (Cut W) (Chart I) C = Functor.flipping.functor from rfl]
  infer_instance

instance [HasColimitsOfShape J C] (d c) :
    PreservesColimitsOfShape J (r.locChartFunctor C d c) := by
  unfold locChartFunctor
  rw [show flipFunctor (Cut W) (Chart I) C = Functor.flipping.functor from rfl]
  infer_instance

lemma IsSheaf.isLimit [HasLimitsOfShape J C]
    [PreservesLimitsOfShape J (colim (J := Cut W) (C := C))]
    {s : Cone L} (hs : IsLimit s) (h : ∀ j, r.IsSheaf (L.obj j)) : r.IsSheaf s.pt where
  toIsWeak := IsWeak.isLimit hs (fun j => (h j).toIsWeak)
  localizes d c _ _ f hf :=
    iso_lim (Functor.whiskerLeft (r.locChartFunctor C d c) ((evaluation _ C).map f))
      (fun j => (h j).localizes d c f hf) hs

lemma IsSheaf.isColimit [HasColimitsOfShape J C]
    {s : Cocone L} (hs : IsColimit s) (h : ∀ j, r.IsSheaf (L.obj j)) : r.IsSheaf s.pt where
  toIsWeak := IsWeak.isColimit hs (fun j => (h j).toIsWeak)
  localizes d c _ _ f hf :=
    iso_colim (Functor.whiskerLeft (r.locChartFunctor C d c) ((evaluation _ C).map f))
      (fun j => (h j).localizes d c f hf) hs

end

private lemma back (d : T) : Sat.translateBack d = (TMap.translate (-d)).functor :=
  CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)


namespace IsWeak


variable (hx : r.IsWeak X)
include hx

lemma cokernel (hy : r.IsWeak Y) (f : X ⟶ Y) : r.IsWeak (cokernel f) :=
  isColimit (colimit.isColimit _) (by rintro (_ | _); exact hx; exact hy)

lemma kernel  (hy : r.IsWeak Y)
    (f : X ⟶ Y) : r.IsWeak (kernel f) :=
  isLimit (limit.isLimit _) (by rintro (_ | _); exact hx; exact hy)

lemma qslot (ps : List (Cut T)) : r.IsWeak (QSlot X ps) := by
  induction ps with
  | nil => exact hx
  | cons p ps ih =>
    have h := QSlot.exact_π (QSlot X ps) p
    apply isColimit h.isCokernel
    rintro (_ | _)
    · change r.IsWeak (Sat.translateBack _ ⋙ _)
      rw [back]
      exact ih.translate _
    · exact ih

end IsWeak

namespace IsSheaf

variable [HasColimitsOfShape (Cut W) C]
variable (hx : r.IsSheaf X)
include hx

lemma cokernel (hy : r.IsSheaf Y) (f : X ⟶ Y) : r.IsSheaf (cokernel f) :=
  isColimit (colimit.isColimit _) (by rintro (_ | _); exact hx; exact hy)

lemma kernel [HasExactColimitsOfShape (Cut W) C] (hy : r.IsSheaf Y)
    (f : X ⟶ Y) : r.IsSheaf (kernel f) :=
  isLimit (limit.isLimit _) (by rintro (_ | _); exact hx; exact hy)

lemma qslot (ps : List (Cut T)) : r.IsSheaf (QSlot X ps) := by
  induction ps with
  | nil => exact hx
  | cons p ps ih =>
    have h := QSlot.exact_π (QSlot X ps) p
    apply isColimit h.isCokernel
    rintro (_ | _)
    · change r.IsSheaf (Sat.translateBack _ ⋙ _)
      rw [back]
      exact ih.translate _
    · exact ih

end IsSheaf

end BSD.P2.RayData

end OAI.NumberTheory.BirchSwinnertonDyer
