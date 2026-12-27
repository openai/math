module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Localization via high sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

namespace RayData
open scoped Cut
variable {I T : Type*} [Finite I]
variable {W : Type} [AddCommGroup W] [PartialOrder W]

lemma path_eventually
    [IsOrderedAddMonoid W] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (r : RayData I W T) [IsDirectedOrder W]
    {P : T → Prop} (h : ∀ᶠ d in r.high, P d) (d c) :
    ∀ᶠ w in atTop, P ((r.path d c).obj w) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((r.eventually_high.mp h) d c)
  obtain ⟨t,ht,htu⟩ := exists_ge_ge 0 u
  exact (eventually_ge_atTop (⟨t,ht⟩ : Cut W)).mono (fun w hw => hu _ (htu.trans hw))

lemma locMap_π
    [IsOrderedAddMonoid W] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    (r : RayData I W T) {F G : T ⥤ C} [IsDirectedOrder W] [HasColimitsOfShape (Cut W) C]
    (a : F ⟶ G) (d c) : ((r.locMap a).app d).app c =
    colimMap (Functor.whiskerLeft (r.path d c) a) := rfl

open QSlot in
private lemma IsSheaf.translateBack
    [IsOrderedAddMonoid W] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {r : RayData I W T} {X : Sh I T C} [IsDirectedOrder W]
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (hx : r.IsSheaf X) (t : T) : r.IsSheaf (Sat.translateBack t ⋙ X) := by
  rw [show Sat.translateBack t = (TMap.translate (-t)).functor from
    CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)]
  exact hx.translate _

variable [IsOrderedAddMonoid W]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable (r : RayData I W T)
variable {F G : T ⥤ C} {X Y : Sh I T C} {d d' : T} {c e : Chart I}
variable [IsDirectedOrder W]

lemma path_final {P : T → Prop} (h : ∀ᶠ d in r.high, P d) (d c) :
    ∃ u : Cut W ⥤ Cut W, u.Final ∧ ∀ w, P ((r.path d c).obj (u.obj w)) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (r.path_eventually h d c)
  let q : Cut W → Cut W := fun x => x + t
  have hq : Monotone q := fun _ _ h => add_le_add_left h t
  exact ⟨hq.functor, hq.final_functor_iff.mpr
    (fun x => ⟨x,le_add_of_nonneg_right t.2⟩), fun w => ht _ (le_add_of_nonneg_left w.2)⟩

variable [HasColimitsOfShape (Cut W) C]
variable [HasExactColimitsOfShape (Cut W) C]


lemma exact_loc {H : T ⥤ C} {a : F ⟶ G} {b : G ⟶ H}
    (h : ∀ᶠ d in r.high, ExactPair (a.app d) (b.app d)) :
    ExactPair (r.locMap a) (r.locMap b) := by
  refine .of_app (fun d => .of_app (fun c => ?_))
  obtain ⟨u,hu,k⟩ := r.path_final h d c
  let v := r.path d c
  let col (F : T ⥤ C) :=
    (Functor.Final.isColimitWhiskerEquiv u _).symm (colimit.isColimit (v ⋙ F))
  exact ExactPair.of_isColimit (col F) (col G) (col H)
    (Functor.whiskerLeft (u ⋙ v) a) (Functor.whiskerLeft (u ⋙ v) b) k
    (fun w => r.locι_locMap a d c (u.obj w))
    (fun w => r.locι_locMap b d c (u.obj w))

namespace IsSheaf

variable {r} {Z : Sh I T C}
variable (hx : r.IsSheaf X) (hy : r.IsSheaf Y)
include hx

def coneColimit (d c) : IsColimit (hx.toIsWeak.cone d c) :=
  (colimit.isColimit _).ofPointIso (i := hx.iso_toChart d c)

include hy

lemma exact_of_high (hz : r.IsSheaf Z) {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : ∀ᶠ d in r.high, ExactPair ((Γmap a).app d) ((Γmap b).app d)) :
    ExactPair a b :=
  (r.exact_loc h).of_iso hx.recon hy.recon hz.recon
    (hx.recon_nat hy _).symm (hy.recon_nat hz _).symm


lemma mono_of_high {a : X ⟶ Y} (h : ∀ᶠ d in r.high, Mono ((Γmap a).app d)) :
    Mono a := by
  suffices ExactPair (0 : X ⟶ X) a from this.mono_iff.mpr rfl
  apply hx.exact_of_high hx hy
  filter_upwards [h] with d hd
  simp only [Γmap_zero]
  exact ⟨zero_comp .., (ShortComplex.exact_iff_mono _ rfl).mpr hd⟩

lemma epi_of_high {a : X ⟶ Y} (h : ∀ᶠ d in r.high, Epi ((Γmap a).app d)) :
    Epi a := by
  suffices ExactPair a (0 : Y ⟶ Y) from this.epi_iff.mpr rfl
  apply hx.exact_of_high hy hy
  filter_upwards [h] with d hd
  simp only [Γmap_zero]
  exact ⟨comp_zero .., (ShortComplex.exact_iff_epi _ rfl).mpr hd⟩

lemma isIso_of_high {a : X ⟶ Y} (h : ∀ᶠ d in r.high, IsIso ((Γmap a).app d)) :
    IsIso a := by
  have : Mono a := hx.mono_of_high hy (h.mono fun d hd => inferInstance)
  have : Epi a := hx.epi_of_high hy (h.mono fun d hd => inferInstance)
  exact isIso_of_mono_of_epi _

lemma ses_of_high (hz : r.IsSheaf Z) {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : ∀ᶠ d in r.high, IsSES ((Γmap a).app d) ((Γmap b).app d)) :
    IsSES a b :=
  ⟨hx.exact_of_high hy hz (h.mono fun _ => IsSES.toExactPair),
    hx.mono_of_high hy (h.mono fun _ => IsSES.mono),
    hy.epi_of_high hz (h.mono fun _ => IsSES.epi)⟩


lemma zero_of_high {a : X ⟶ Y} (h : ∀ᶠ d in r.high, (Γmap a).app d = 0) :
    a = 0 := by
  suffices ExactPair a (𝟙 Y) from (Category.comp_id _).symm.trans this.zero
  apply hx.exact_of_high hy hy
  filter_upwards [h] with d hd
  rw [hd, Γmap_id, NatTrans.id_app]
  exact ⟨zero_comp .., (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono (𝟙 _)))⟩

lemma ext_high {a b : X ⟶ Y} (h : ∀ᶠ d in r.high, (Γmap a).app d = (Γmap b).app d) :
    a = b := by
  rw [← sub_eq_zero]
  apply hx.zero_of_high hy
  rw [show Γmap (a - b) = Γmap a - Γmap b from (sectionsFunctor I T C).map_sub]
  filter_upwards [h] with d hd
  exact sub_eq_zero.mpr hd

omit hy
open QSlot

lemma reg_of_high {p : Cut T} (h : ∀ᶠ d in r.high, Mono (inc (Γ X) p d)) :
    Reg X p := by
  have : Mono (increase X p) := (hx.translateBack p).mono_of_high hx h
  intro d
  change Mono ((increase X p).app d)
  infer_instance

lemma reg_iff (p : Cut T) : Reg X p ↔ Reg (Γ X) p :=
  ⟨fun h => h.map _, fun h => hx.reg_of_high (.of_forall h)⟩

lemma killed_of_high {p : Cut T} (h : ∀ᶠ d in r.high, inc (Γ X) p d = 0) :
    Killed X p := by
  have hz : increase X p = 0 := (hx.translateBack p).zero_of_high hx h
  intro d
  exact NatTrans.congr_app hz d

lemma killed_iff (p : Cut T) : Killed X p ↔ Killed (Γ X) p :=
  ⟨fun h => h.map _, fun h => hx.killed_of_high (.of_forall h)⟩

end IsSheaf
end RayData
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
