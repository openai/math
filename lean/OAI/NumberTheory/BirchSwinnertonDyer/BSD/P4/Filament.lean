module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open SharedCat Opposite

structure Filament (C : Type*) [Category* C] where
  V : C
  trim : ℤ → (V ⟶ V)
  high {k l} : k ≤ l → trim l ≫ trim k = trim l

namespace Filament
variable {C : Type*} [Category* C] [Abelian C]
    (X Y : Filament C)

attribute [reassoc] high

def tail (k : ℤ) := equalizer (X.trim k) (𝟙 _)
def incl (k : ℤ) : X.tail k ⟶ X.V := equalizer.ι _ _
def proj (k : ℤ) : X.V ⟶ X.tail k :=
  equalizer.lift (X.trim k) ((X.high le_rfl).trans (Category.comp_id _).symm)

instance (k) : Mono (X.incl k) :=
  inferInstanceAs (Mono (equalizer.ι (X.trim k) (𝟙 _)))

@[reassoc (attr := simp)]
lemma proj_incl (k) : X.proj k ≫ X.incl k = X.trim k :=
  equalizer.lift_ι _ _

@[reassoc]
lemma incl_trim {k l} (h : l ≤ k) : X.incl k ≫ X.trim l = X.incl k := by
  have ht : X.incl k ≫ X.trim k = X.incl k :=
    (equalizer.condition ..).trans (Category.comp_id _)
  rw [← ht, Category.assoc, X.high h]

@[reassoc (attr := simp)]
lemma incl_proj (k) : X.incl k ≫ X.proj k = 𝟙 _ := by
  rw [← cancel_mono (X.incl k), Category.assoc, X.proj_incl, X.incl_trim le_rfl, Category.id_comp]

@[instance_reducible] def tails : ℤᵒᵖ ⥤ C where
  obj k := X.tail k.unop
  map {k l} _ := X.incl k.unop ≫ X.proj l.unop
  map_id k := X.incl_proj _
  map_comp f g := by
    rw [Category.assoc, X.proj_incl_assoc, X.incl_trim_assoc (leOfHom f.unop)]

def ins : X.tails ⟶ (Functor.const _).obj X.V where
  app k := X.incl k.unop
  naturality _ _ f := by
    change (_ ≫ _) ≫ _ = _ ≫ 𝟙 _
    erw [Category.assoc, X.proj_incl, X.incl_trim (leOfHom f.unop), Category.comp_id]

local notation "U" => IP.const

abbrev strands := X.tails ⋙ U

instance : HasLimit X.strands := by
  change HasLimit ((X.tails ⋙ Pro.const) ⋙ Ind.yoneda)
  infer_instance

def S := colimit X.strands
def K := limit X.strands

def feed (k : ℤ) : IP.const.obj (X.tail k) ⟶ X.S :=
  colimit.ι X.strands (op k)

def base : X.strands ⟶ (Functor.const _).obj (IP.const.obj X.V) where
  app k := IP.const.map (X.ins.app k)
  naturality _ _ f := by
    change IP.const.map (X.tails.map f) ≫ _ = _ ≫ 𝟙 _
    erw [← IP.const.map_comp, X.ins.naturality]
    erw [show ((Functor.const _).obj X.V).map f = 𝟙 _ from rfl,
      Category.comp_id, Category.comp_id]

def see : X.S ⟶ IP.const.obj X.V :=
  colimit.desc X.strands ⟨_, X.base⟩

@[reassoc (attr := simp)]
lemma feed_see (k) : X.feed k ≫ X.see = IP.const.map (X.incl k) :=
  colimit.ι_desc (F := X.strands) ⟨_, X.base⟩ (op k)

instance : Mono X.see := by
  have := IsFiltered.isConnected ℤᵒᵖ
  have hb (k) : Mono (X.base.app k) := inferInstanceAs (Mono (IP.const.map (X.incl k.unop)))
  have := NatTrans.mono_of_mono_app X.base
  exact colim.map_mono' X.base (colimit.isColimit _) (isColimitConstCocone _ _) X.see
    (fun k => (X.feed_see k.unop).trans (Category.comp_id _).symm)

lemma s_ext {A : IP C} {f g : X.S ⟶ A}
    (h : ∀ k, X.feed k ≫ f = X.feed k ≫ g) : f = g :=
  colimit.hom_ext (fun k => h k.unop)

def tap (k : ℤ) : IP.const.obj X.V ⟶ X.S :=
  IP.const.map (X.proj k) ≫ X.feed k

@[reassoc]
lemma tap_see (k) : X.tap k ≫ X.see = IP.const.map (X.trim k) := by
  rw [tap, Category.assoc, feed_see, ← IP.const.map_comp, proj_incl]

def peak (k : ℤ) : X.K ⟶ IP.const.obj (X.tail k) :=
  limit.π X.strands (op k)

def dim : X.K ⟶ IP.const.obj X.V :=
  X.peak 0 ≫ IP.const.map (X.incl 0)

@[reassoc]
lemma peak_incl (k) : X.peak k ≫ IP.const.map (X.incl k) = X.dim := by
  have aux {k l : ℤ} (h : k ≤ l) :
      X.peak k ≫ IP.const.map (X.incl k) = X.peak l ≫ IP.const.map (X.incl l) := by
    change limit.π X.strands (op k) ≫ X.base.app _ = _
    erw [← limit.w_assoc X.strands (homOfLE h).op, X.base.naturality]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  exact (le_total k 0).elim aux (fun h => (aux h).symm)

instance : Mono X.dim := ⟨by
  intro _ f g h
  apply limit.hom_ext
  rintro ⟨k⟩
  change f ≫ X.peak k = g ≫ X.peak k
  rw [← cancel_mono (IP.const.map (X.incl k)), Category.assoc, Category.assoc,
    X.peak_incl, h]⟩

@[reassoc]
lemma dim_trim (k) : X.dim ≫ IP.const.map (X.trim k) = X.dim := by
  rw [← X.peak_incl k, Category.assoc, ← IP.const.map_comp, X.incl_trim le_rfl]

def fade : X.K ⟶ X.S := X.peak 0 ≫ X.feed 0

@[reassoc]
lemma fade_see : X.fade ≫ X.see = X.dim := by
  rw [fade, Category.assoc, feed_see, peak_incl]

instance : Mono X.fade := mono_of_mono_fac X.fade_see

@[reassoc]
lemma peak_feed (k) : X.peak k ≫ X.feed k = X.fade := by
  rw [← cancel_mono X.see, Category.assoc, feed_see, peak_incl, fade_see]

instance (k) : Mono (X.peak k) := mono_of_mono_fac (X.peak_feed k)

lemma k_lift {A : IP C} (f : A ⟶ IP.const.obj X.V)
    (h : ∀ k, f ≫ IP.const.map (X.trim k) = f) :
    ∃ g, g ≫ X.dim = f := by
  let w k := f ≫ IP.const.map (X.proj k)
  have hw k : w k ≫ IP.const.map (X.incl k) = f := by
    rw [show w k = _ from rfl, Category.assoc, ← IP.const.map_comp, X.proj_incl, h]
  let c : Cone X.strands :=
    { pt := A
      π := {
        app k := w k.unop
        naturality i j _ := by
          change 𝟙 _ ≫ _ = _ ≫ IP.const.map (_ ≫ _)
          erw [Category.id_comp, IP.const.map_comp, ← Category.assoc, hw] } }
  exact ⟨limit.lift _ c, (limit.lift_π_assoc c (op 0) _).trans (hw _)⟩

lemma s_lift {A : IP C} (f : A ⟶ IP.const.obj X.V)
    {ι : Type*} {B : ι → IP C} (e : ∀ i, B i ⟶ A)
    (cancel : ∀ {Z} {g g' : A ⟶ Z}, (∀ i, e i ≫ g = e i ≫ g') → g = g')
    (h : ∀ i, ∃ k, e i ≫ f ≫ IP.const.map (X.trim k) = e i ≫ f) :
    ∃ g, g ≫ X.see = f := by
  have hf : f ≫ cokernel.π X.see = 0 := by
    apply cancel
    intro i
    obtain ⟨k, hk⟩ := h i
    rw [← Category.assoc, ← hk, ← X.tap_see k]
    simp
  exact ⟨Abelian.monoLift _ _ hf, Abelian.monoLift_comp ..⟩

def carries (f : X.V ⟶ Y.V) (k l : ℤ) : Prop :=
  X.trim k ≫ f ≫ Y.trim l = X.trim k ≫ f

lemma incl_carries {f : X.V ⟶ Y.V} {k l} (h : X.carries Y f k l) :
    X.incl k ≫ f ≫ Y.trim l = X.incl k ≫ f := by
  rw [← X.incl_trim (le_refl k), Category.assoc, h, Category.assoc]

lemma s_map (f : X.V ⟶ Y.V) (h : ∀ k, ∃ l, X.carries Y f k l) :
    ∃ g, g ≫ Y.see = X.see ≫ IP.const.map f := by
  apply Y.s_lift _ X.feed X.s_ext
  intro k
  obtain ⟨l, hl⟩ := h k
  refine ⟨l, ?_⟩
  rw [Category.assoc, X.feed_see_assoc, X.feed_see_assoc]
  simp only [← IP.const.map_comp, X.incl_carries Y hl]

lemma k_map (f : X.V ⟶ Y.V) (h : ∀ l, ∃ k, X.carries Y f k l) :
    ∃ g, g ≫ Y.dim = X.dim ≫ IP.const.map f := by
  apply Y.k_lift
  intro l
  obtain ⟨k, hk⟩ := h l
  rw [← X.peak_incl k]
  simp only [Category.assoc, ← IP.const.map_comp, X.incl_carries Y hk]

end BSD.P4.Filament

end OAI.NumberTheory.BirchSwinnertonDyer
