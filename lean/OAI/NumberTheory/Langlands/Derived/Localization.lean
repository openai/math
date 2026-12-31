module

public import OAI.NumberTheory.Langlands.Derived.Null
public import OAI.NumberTheory.Langlands.VerdierDef
import OAI.NumberTheory.Langlands.Derived.Cells

/-! Localization by totals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

structure Localization (i : A ⥤ C) (F : C ⥤ D) : Prop
    extends Complexes i, Fractions (C.thick (Tot i)) F where
  exact : TriCat.Exact F

namespace Localization

variable [Abel A] {i : A ⥤ C} [i.Additive] {F : C ⥤ D}
variable (L : Localization i F)
include L

lemma eff_of_zero {Y} (h : IsZero (F.obj Y)) : Eff i Y :=
  by simpa using L.eff (L.isZero_iff.mp h) 0

omit [Abel A] in
lemma ses {X Y Z : A} {u : Mor X Y} {p : Mor Y Z} (s : ShortA u p) :
    ∃ (W : C) (v : i.obj Y ⟶ W) (q : W ⟶ i.obj Z),
      C.tri (arr i u) v ∧ v ≫ q = arr i p ∧ IsIso (F.map q) := by
  obtain ⟨W, v, t⟩ := C.cone (arr i u)
  have e : arr i u ≫ arr i p = 0 := by rw [← arr_seq, s.zero, arr_zero]
  obtain ⟨q, hq⟩ := t.desc e
  obtain ⟨T, w, t'⟩ := C.cone q
  have g : Tot i T := ⟨_, _, _, _, _, _, _, _, _, s, t, hq, t'⟩
  exact ⟨_, _, _, t, hq, (L.exact t').iso₁ (L.isZero_iff.mpr (C.le_thick _ _ g))⟩

omit [Abel A] in
lemma short : ExactShort (i ⋙ F) := by
  intro X Y Z u p s
  obtain ⟨W, v, q, t, e, h⟩ := L.ses s
  rw [arr_comp, arr_comp, ← e, Functor.map_comp]
  change D.tri (F.map (arr i u)) (F.map v ≫ F.map q)
  exact (L.exact t).of_iso (.refl _) (.refl _) (asIso (F.map q))

/-- Morphisms lift along the quotient after an epi. -/
lemma lift {X Y} (f : F.obj (i.obj X) ⟶ F.obj Y) :
    ∃ (U : A) (p : Mor U X) (g : i.obj U ⟶ Y),
      p.Epic ∧ F.map (arr i p) ≫ f = F.map g := by
  obtain ⟨Z, v, h, hv, hf⟩ := L.cospan f
  obtain ⟨T, u, t⟩ := C.cone v
  obtain ⟨U, p, hp, h⟩ := L.eff_of_zero ((L.exact t).iso₁_iff.mp hv) X (h ≫ u)
  rw [← Category.assoc] at h
  obtain ⟨g, hg⟩ := t.lift h
  exact ⟨U, p, g, hp, (cancel_mono (F.map v)).mp
    (by rw [Category.assoc, hf, ← Functor.map_comp, ← hg, Functor.map_comp])⟩

/-- Morphisms killed in the quotient vanish after an epi. -/
lemma reflects {X Y} (f g : i.obj X ⟶ Y) (eqn : F.map f = F.map g) :
    ∃ (U : A) (p : Mor U X), p.Epic ∧ arr i p ≫ f = arr i p ≫ g := by
  obtain ⟨Z, v, hv, e⟩ := L.cancel_tgt eqn
  obtain ⟨T, u, t⟩ := C.fiber v
  have e' : (f - g) ≫ v = 0 := by rw [Preadditive.sub_comp, e, sub_self]
  obtain ⟨h, hh⟩ := t.lift e'
  obtain ⟨U, p, hp, h⟩ := L.eff_of_zero ((L.exact t).iso₂_iff.mp hv) X h
  refine ⟨U, p, hp, ?_⟩
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← hh, ← Category.assoc, h, zero_comp]

lemma faithful {X Y : A} {f g : Mor X Y} (e : arr (i ⋙ F) f = arr (i ⋙ F) g) :
    f = g := by
  obtain ⟨U, p, hp, h⟩ := L.reflects (arr i f) (arr i g) e
  rw [← arr_seq, ← arr_seq] at h
  exact hp.cancel.mp (L.inject h)

end Localization

end OAI.NumberTheory.Langlands.Derived
