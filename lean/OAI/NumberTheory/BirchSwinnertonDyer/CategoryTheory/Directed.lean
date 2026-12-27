module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# Directed joins of subobjects

Categorical AB5 gives the lattice law interchanging finite meets with directed
joins (within the corresponding universe). And a directed system of subobjects
has colimit their join.
-/

public section
noncomputable section

universe v u w w'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat
namespace CategoryTheory
open _root_.CategoryTheory
open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

namespace Limits.IsColimit
open _root_.CategoryTheory.Limits.IsColimit

variable {J : Type w} [Category.{w'} J] {F : J ⥤ C} {c : Cocone F}

/-- Typed leg. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.Cocone.leg (c : Cocone F) (j : J) :
    F.obj j ⟶ c.pt := c.ι.app j

omit [Abelian C] in
lemma leg_desc (hc : IsColimit c) (d : Cocone F) (j : J) :
    c.leg j ≫ hc.desc d = d.leg j := hc.fac d j

open Subobject

lemma iSup_image_eq_top [SubobjectComplete C] (hc : IsColimit c) :
    ⨆ j, imageSubobject (c.leg j) = ⊤ := by
  let S := ⨆ j, imageSubobject (c.leg j)
  have h : S.proj = 0 := by
    apply hc.hom_ext
    intro j
    rw [comp_zero]
    rw [← image_le_kernel_iff, ← pull_bot, pull_proj_bot]
    exact le_iSup (fun j => imageSubobject (c.leg j)) j
  rw [show (⨆ j, imageSubobject (c.leg j)) = pull S.proj ⊥ by simp [S], h, pull_zero]

lemma image_eq_iSup [SubobjectComplete C] (hc : IsColimit c) (f : c.pt ⟶ X) :
    imageSubobject f = ⨆ j, imageSubobject (c.leg j ≫ f) := by
  simp only [image_comp]
  rw [← push_top f, ← hc.iSup_image_eq_top, push_iSup]

variable [IsConnected J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

lemma mono_of_mono_comp (hc : IsColimit c) (f : c.pt ⟶ X)
    (h : ∀ j, Mono (c.leg j ≫ f)) : Mono f := by
  let g : F ⟶ (Functor.const J).obj X := c.ι ≫ (Functor.const J).map f
  have : ∀ j, Mono (g.app j) := h
  have := NatTrans.mono_of_mono_app g
  exact colim.map_mono' g hc (isColimitConstCocone J X) f fun j => (Category.comp_id _).symm

def of_mono_iSup_image [SubobjectComplete C] (hm : ∀ j, Mono (c.leg j))
    (h : ⨆ j, imageSubobject (c.leg j) = ⊤) : IsColimit c := by
  let k := colimit.isColimit F
  have : IsIso (k.desc c) := by
    rw [isIso_iff_mono_and_epi]
    constructor
    · exact k.mono_of_mono_comp _ fun j => by rw [k.leg_desc]; exact hm j
    · rw [← image_eq_top_iff, k.image_eq_iSup]
      simpa only [k.leg_desc] using h
  exact k.ofPointIso

end Limits.IsColimit

namespace Subobject
open _root_.CategoryTheory.Subobject

attribute [local instance] IsFiltered.isConnected

variable {ι : Type w} [Preorder ι] {S : ι → Subobject X}

/-- Directed system associated to a family of subobjects. -/
@[expose] def directedSystem (h : Monotone S) : ι ⥤ C where
  obj i := S i
  map f := ofLE _ _ (h (leOfHom f))

variable [SubobjectComplete C]

/-- Cocone to any upper bound. -/
@[expose] def directedCocone (h : Monotone S) (T : Subobject X) (ht : ∀ i, S i ≤ T) :
    Cocone (directedSystem h) where
  pt := T
  ι := {
    app i := ofLE _ _ (ht i)
    naturality i j f := by
      change ofLE _ _ (h (leOfHom f)) ≫ ofLE _ _ (ht j) = ofLE _ _ (ht i) ≫ 𝟙 _
      simp
  }

variable [IsFiltered ι] [HasColimitsOfShape ι C] [HasExactColimitsOfShape ι C]

/-- The join is the colimit. -/
def directedIsColimit (h : Monotone S) :
    IsColimit (directedCocone h (⨆ i, S i) (le_iSup S)) := by
  let T := ⨆ i, S i
  apply Limits.IsColimit.of_mono_iSup_image
  · intro i
    exact inferInstanceAs (Mono ((S i).ofLE T (le_iSup S i)))
  · change (⨆ i, imageSubobject ((S i).ofLE T (le_iSup S i))) = ⊤
    apply push_injective T.arrow
    rw [push_iSup, push_arrow_top]
    refine iSup_congr fun i => ?_
    rw [← image_comp, ofLE_arrow, imageSubobject_mono, mk_arrow]

omit [SubobjectComplete C] in
lemma inf_eq_bot_iff_mono (T S : Subobject X) :
    T ⊓ S = ⊥ ↔ Mono (S.arrow ≫ T.proj) := by
  rw [← kernel_eq_bot_iff, kernel_comp, ← pull_bot, pull_proj_bot]
  rw [← (push_injective S.arrow).eq_iff (a := pull S.arrow T),
    push_pull, imageSubobject_mono, mk_arrow, push_bot]
  rw [inf_comm]

lemma inf_iSup_eq_bot (h : Monotone S) (T : Subobject X)
    (ht : ∀ i, T ⊓ S i = ⊥) : T ⊓ (⨆ i, S i) = ⊥ := by
  rw [inf_eq_bot_iff_mono]
  apply (directedIsColimit h).mono_of_mono_comp
  intro i
  change Mono ((S i).ofLE _ (le_iSup S i) ≫ (⨆ i, S i).arrow ≫ T.proj)
  rw [← Category.assoc, ofLE_arrow, ← inf_eq_bot_iff_mono]
  exact ht i

lemma inf_iSup_of_monotone (h : Monotone S) (T : Subobject X) :
    T ⊓ (⨆ i, S i) = ⨆ i, T ⊓ S i := by
  apply le_antisymm
  · let K := ⨆ i, T ⊓ S i
    have hk : kernelSubobject K.proj = K := by rw [← pull_bot, pull_proj_bot]
    have ht : kernelSubobject K.proj ≤ T := hk.trans_le (iSup_le fun _ => _root_.inf_le_left)
    change _ ≤ K
    apply le_trans _ hk.le
    rw [← push_eq_bot_iff, inf_comm T, push_inf_of_le _ ht, push_iSup, inf_comm]
    apply inf_iSup_eq_bot (fun _ _ hij => push_mono _ (h hij))
    intro i
    rw [inf_comm, ← push_inf_of_le _ ht, push_eq_bot_iff, hk, inf_comm]
    exact le_iSup (fun i => T ⊓ S i) i
  · exact iSup_le fun i => inf_le_inf_left _ (le_iSup S i)

lemma pull_iSup_of_monotone (h : Monotone S) (f : Y ⟶ X) :
    pull f (⨆ i, S i) = ⨆ i, pull f (S i) := by
  have hk : kernelSubobject f ≤ ⨆ i, pull f (S i) :=
    le_iSup_of_le (Classical.arbitrary ι) (kernel_le_pull ..)
  rw [← pull_push_of_le hk, push_iSup]
  simp only [push_pull]
  rw [← inf_iSup_of_monotone h, ← push_pull, pull_push_of_le (kernel_le_pull ..)]

/-- Cocone of inclusions. -/
@[expose] def unionCocone (h : Monotone S) : Cocone (directedSystem h) where
  pt := X
  ι := {
    app i := (S i).arrow
    naturality _ _ f := (ofLE_arrow (h (leOfHom f))).trans (Category.comp_id _).symm
  }

def unionIsColimit (h : Monotone S) (ht : ⨆ i, S i = ⊤) :
    IsColimit (unionCocone h) :=
  Limits.IsColimit.of_mono_iSup_image (fun i => inferInstanceAs (Mono (S i).arrow)) (by
    change (⨆ i, imageSubobject (S i).arrow) = ⊤
    simp only [imageSubobject_mono, mk_arrow, ht])

lemma glue_exists (h : Monotone S) (ht : ⨆ i, S i = ⊤)
    (f : ∀ i, (S i : C) ⟶ Y)
    (hf : ∀ {i j} (hij : i ≤ j), (S i).ofLE _ (h hij) ≫ f j = f i) :
    ∃ g : X ⟶ Y, ∀ i, (S i).arrow ≫ g = f i := by
  let c : Cocone (directedSystem h) := {
    pt := Y
    ι := {
      app := f
      naturality _ _ u := (hf (leOfHom u)).trans (Category.comp_id _).symm
    }
  }
  exact ⟨(unionIsColimit h ht).desc c, (unionIsColimit h ht).fac c⟩

end Subobject
end CategoryTheory

end OAI.NumberTheory.BirchSwinnertonDyer
