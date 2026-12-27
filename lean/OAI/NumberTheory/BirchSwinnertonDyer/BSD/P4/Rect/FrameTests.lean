module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightTests

/-!
# Preserving and reflecting the pointwise frame laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat

universe v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type*}

theorem tests_ses {A B E : C} {f : A ⟶ B} {g : B ⟶ E}
    {P : ObjectProperty C} {T : ι → C ⥤ D} [∀ i, (T i).Additive]
    (t : Tests P T) (ha : P A) (hb : P B) (he : P E)
    (h : ∀ i, IsSES ((T i).map f) ((T i).map g)) : IsSES f g := by
  let S : ShortComplex C := .mk f g (t.map_zero_reflect _ ha he fun i ↦ by
    simpa using (h i).zero)
  exact (t.shortExact_reflect S ha hb he fun i ↦ (h i).shortExact).ses

namespace FrameLaw

variable {p : Cfg} {r : Rate p} {X : Raw p C}


theorem post (h : FrameLaw X r) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    FrameLaw (X.post F) r where
  toSightLaw := h.toSightLaw.post F
  high_out h₁ := F.map_isZero (h.high_out h₁)
  high_dead s c a dead := F.map_isZero (h.high_dead s c a dead)
  band_dead s v k l dead := F.map_isZero (h.band_dead s v k l dead)
  band_empty s v _ _ e := F.map_isZero (h.band_empty s v e)
  scroll_id s v k l := by simpa using! F.congr_map (h.scroll_id s v k l)
  scroll_scroll a b c := by simpa using! F.congr_map (h.scroll_scroll a b c)
  band_ses s v _ _ _ i j := (h.band_ses s v i j).map F
  carry_id s c a := by simpa using! F.congr_map (h.carry_id s c a)
  carry_carry a b c := by simpa using! F.congr_map (h.carry_carry a b c)
  expand_scroll a b c d := by simpa using! F.congr_map (h.expand_scroll a b c d)
  expand_ses a b := (h.expand_ses a b).map F
  expand_detect a b := @Functor.map_mono _ _ _ _ F _ _ _ _ (h.expand_detect a b)
  see_ses a b := (h.see_ses a b).map F
  see_turn a b := by simpa using! F.congr_map (h.see_turn a b)
  thick_act a b x y := by simpa using! F.congr_map (h.thick_act a b x y)

theorem reflect {P : ObjectProperty C} {T : ι → C ⥤ D} [∀ i, (T i).Additive]
    (t : Tests P T) (hx : ∀ a, P (X.obj a)) (h : ∀ i, FrameLaw (X.post (T i)) r) :
    FrameLaw X r where
  toSightLaw := SightLaw.reflect t (fun x ↦ hx (.eye x)) fun i ↦ (h i).toSightLaw
  high_out h₁ := t.isZero_reflect (hx _) fun i ↦ (h i).high_out h₁
  high_dead s c a dead := t.isZero_reflect (hx _) fun i ↦ (h i).high_dead s c a dead
  band_dead s v k l dead := t.isZero_reflect (hx _) fun i ↦ (h i).band_dead s v k l dead
  band_empty s v _ _ e := t.isZero_reflect (hx _) fun i ↦ (h i).band_empty s v e
  scroll_id s v k l := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).scroll_id s v k l
  scroll_scroll a b c :=
    t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).scroll_scroll a b c
  band_ses s v _ _ _ i j := tests_ses t (hx _) (hx _) (hx _) fun n ↦ (h n).band_ses s v i j
  carry_id s c a := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).carry_id s c a
  carry_carry a b c := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).carry_carry a b c
  expand_scroll a b c d :=
    t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).expand_scroll a b c d
  expand_ses a b := tests_ses t (hx _) (hx _) (hx _) fun n ↦ (h n).expand_ses a b
  expand_detect a b := t.mono_reflect _ (hx _) (hx _) fun i ↦ (h i).expand_detect a b
  see_ses a b := tests_ses t (hx _) (hx _) (hx _) fun n ↦ (h n).see_ses a b
  see_turn a b := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).see_turn a b
  thick_act a b x y := t.eq_reflect (hx _) (hx _) fun i ↦ by simpa using! (h i).thick_act a b x y
end FrameLaw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
