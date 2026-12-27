module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests

/-!
# Testing and preserving the finite reading laws

These use no information about sections. Preservation after additive
realization needs only one class of epimorphisms to remain epic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars

open SharedCat

universe v v' u u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {ι : Type*}

namespace Bisect

variable {A B E : C} {f : A ⟶ B} {g : A ⟶ E}

section
variable [Preadditive C]

theorem iff :
    Bisect f g ↔ ∃ (l : B ⟶ A) (r : E ⟶ A), l ≫ f = 𝟙 _ ∧ l ≫ g = 0 ∧
      r ≫ f = 0 ∧ r ≫ g = 𝟙 _ ∧ f ≫ l + g ≫ r = 𝟙 _ := by
  constructor
  · intro h
    obtain ⟨l,lf,lg⟩ := h.pair (𝟙 _) 0
    obtain ⟨r,rf,rg⟩ := h.pair 0 (𝟙 _)
    exact ⟨l,r,lf,lg,rf,rg,h.joint
      (by simp [Preadditive.add_comp, lf, rf])
      (by simp [Preadditive.add_comp, lg, rg])⟩
  · rintro ⟨l,r,lf,lg,rf,rg,h⟩
    constructor
    · intro Z a b ef eg
      rw [← Category.comp_id a, ← Category.comp_id b, ← h,
        Preadditive.comp_add, Preadditive.comp_add]
      simp only [← Category.assoc, ef, eg]
    · intro Z a b
      exact ⟨a ≫ l + b ≫ r, by simp [Preadditive.add_comp, lf, rf],
        by simp [Preadditive.add_comp, lg, rg]⟩


theorem map [Preadditive D] (h : Bisect f g) (F : C ⥤ D) [F.Additive] :
    Bisect (F.map f) (F.map g) := by
  obtain ⟨l,r,lf,lg,rf,rg,all⟩ := iff.mp h
  apply iff.mpr
  refine ⟨F.map l, F.map r, ?_⟩
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    ← F.map_comp, ← F.map_add, all, lf, lg, rf, rg]
  simp

theorem biprod [HasBinaryBiproduct B E] :
    Bisect (biprod.fst : B ⊞ E ⟶ B) biprod.snd :=
  iff.mpr ⟨biprod.inl, biprod.inr, by simp⟩

end

/-- Two test pairs with a comparison map give an isomorphism. -/
theorem isIso (h : Bisect f g) {A'} {f' : A' ⟶ B} {g' : A' ⟶ E} (h' : Bisect f' g')
    (i : A ⟶ A') (fi : i ≫ f' = f) (gi : i ≫ g' = g) : IsIso i := by
  obtain ⟨j,jf,jg⟩ := h.pair f' g'
  exact ⟨j, h.joint (by simp [jf,fi]) (by simp [jg,gi]),
    h'.joint (by simp [fi,jf]) (by simp [gi,jg])⟩

theorem pre (h : Bisect f g) {A'} (i : A' ⟶ A) [IsIso i] :
    Bisect (i ≫ f) (i ≫ g) where
  joint hf hg := (cancel_mono i).mp (h.joint (by simpa) (by simpa))
  pair x y :=
    let ⟨a,af,ag⟩ := h.pair x y
    ⟨a ≫ inv i, by simp [af,ag]⟩


theorem reflect [Abelian C] [Abelian D] {P : ObjectProperty C} {T : ι → C ⥤ D}
    [∀ i, (T i).Additive] (t : Tests P T) (ha : P A) (hb : P B) (he : P E)
    (h : ∀ i, Bisect ((T i).map f) ((T i).map g)) : Bisect f g := by
  have : IsIso (biprod.lift f g) :=
    t.isIso_reflect _ ha (t.biprod hb he) fun i ↦
      (h i).isIso (Bisect.biprod.map (T i)) _
        (by simp [← Functor.map_comp]) (by simp [← Functor.map_comp])
  simpa using biprod.pre (biprod.lift f g)

end Bisect
namespace SightLaw

variable {p : Cfg} {X : Sight p C}

section

variable [Preadditive C] [Preadditive D]

theorem post_of_epi (h : SightLaw X) (F : C ⥤ D) [F.Additive]
    (epi : ∀ {s : p.Plays} {B} (b : Thick p.height s B), Epi (F.map (X.showCell b))) :
    SightLaw (X.post F) where
  act_id A := by simpa using! F.congr_map (h.act_id A)
  act_act a b := by simpa using! F.congr_map (h.act_act a b)
  cell_split _ _ hi _ := (h.cell_split _ _ hi _).map F
  cell_empty _ e := F.map_isZero (h.cell_empty _ e)
  turn_id s I := by simpa using! F.congr_map (h.turn_id s I)
  turn_turn a b c := by simpa using! F.congr_map (h.turn_turn a b c)
  step_split s I c := (h.step_split s I c).map F
  step_empty _ _ e := F.map_isZero (h.step_empty _ _ e)
  step_dead _ _ e := F.map_isZero (h.step_dead _ _ e)
  skim_turn st ab a b := by simpa using! F.congr_map (h.skim_turn st ab a b)
  showCell_skim e a b := by simpa using! F.congr_map (h.showCell_skim e a b)
  epi_showCell := epi

theorem post (h : SightLaw X) (F : C ⥤ D) [F.Additive] [F.PreservesEpimorphisms] :
    SightLaw (X.post F) :=
  h.post_of_epi F fun b ↦ by have := h.epi_showCell b; infer_instance

end


theorem reflect [Abelian C] [Abelian D] {P : ObjectProperty C} {T : ι → C ⥤ D}
    [∀ i, (T i).Additive] (t : Tests P T) (hx : ∀ a, P (X.obj a))
    (h : ∀ i, SightLaw (X.post (T i))) : SightLaw X where
  act_id A := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).act_id A
  act_act a b := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).act_act a b
  cell_split A j hj c := Bisect.reflect t (hx _) (hx _) (hx _) fun i ↦
    (h i).cell_split A j hj c
  cell_empty _ e := t.isZero_reflect (hx _) fun i ↦ (h i).cell_empty _ e
  turn_id s I := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).turn_id s I
  turn_turn a b c := t.eq_reflect (hx _) (hx _) fun i ↦ by
    simpa using! (h i).turn_turn a b c
  step_split s I c := Bisect.reflect t (hx _) (hx _) (hx _) fun i ↦
    (h i).step_split s I c
  step_empty _ _ e := t.isZero_reflect (hx _) fun i ↦ (h i).step_empty _ _ e
  step_dead _ _ e := t.isZero_reflect (hx _) fun i ↦ (h i).step_dead _ _ e
  skim_turn st ab a b := t.eq_reflect (hx _) (hx _) fun i ↦ by
    simpa using! (h i).skim_turn st ab a b
  showCell_skim e a b := t.eq_reflect (hx _) (hx _) fun i ↦ by
    simpa using! (h i).showCell_skim e a b
  epi_showCell b := t.epi_reflect _ (hx _) (hx _) fun i ↦ (h i).epi_showCell b

end SightLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
