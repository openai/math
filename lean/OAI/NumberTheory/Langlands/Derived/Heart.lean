module

public import OAI.NumberTheory.Langlands.Derived.Localization.Vanishing
import OAI.NumberTheory.Langlands.Derived.Cells
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-! The embedded heart. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

lemma neg_cancel [Abel A] {j : A ⥤ D}
    (s : ExactShort j)
    (neg : ∀ X, Orth j (D.shift (j.obj X) (-1)))
    {U X Y : A} {p : Mor U X} (hp : p.Epic)
    {f g : j.obj X ⟶ j.obj Y} (e : arr j p ≫ f = arr j p ≫ g) :
    f = g := by
  obtain ⟨K, u, k⟩ := ker hp
  obtain ⟨_, t⟩ := (s k).rot (D.shift_one (j.obj K))
  exact t.desc_ext (((D.shift_one _).hom_zero (D.shift_neg_one _)).mpr (neg Y K)) e

namespace Localization

variable [Abel A] {i : A ⥤ C} [i.Additive] {F : C ⥤ D} [F.Additive]
variable (L : Localization i F)
include L

omit [F.Additive] in
private lemma lower {X Y : A} (f : (i ⋙ F).obj X ⟶ (i ⋙ F).obj Y) :
    ∃ (U : A) (p : Mor U X) (g : Mor U Y), p.Epic ∧ arr (i ⋙ F) p ≫ f = arr (i ⋙ F) g := by
  obtain ⟨U, p, g, hp, e⟩ := L.lift (X := X) (Y := i.obj Y) f
  obtain ⟨g, rfl⟩ := L.full g
  exact ⟨U, p, g, hp, e⟩

lemma full_up {X Y : A} (f : (i ⋙ F).obj X ⟶ (i ⋙ F).obj Y) :
    ∃ g : Mor X Y, arr (i ⋙ F) g = f := by
  obtain ⟨U, p, g, hp, e⟩ := L.lower f
  obtain ⟨K, u, k⟩ := ker hp
  have a : u ≫ₐ g = 0 := by
    apply L.faithful
    rw [arr_seq, ← e, ← Category.assoc, ← arr_seq, k.zero, arr_zero, arr_zero, zero_comp]
  obtain ⟨g, rfl, _⟩ := k.cokernel g a
  exact ⟨g, neg_cancel L.short (fun _ => L.neg _ (by decide)) hp (by rw [← arr_seq, e])⟩

lemma pos (Y) {n : ℤ} (hn : 0 < n) :
    Eff (i ⋙ F) (D.shift ((i ⋙ F).obj Y) n) := by
  suffices h : Eff (i ⋙ F) (F.obj (C.shift (i.obj Y) n)) from
    h.iso (L.exact.shift ..).some
  intro X f
  obtain ⟨U, p, g, hp, e⟩ := L.lift (X := X) f
  rw [L.orth Y hn.ne' U g, Functor.map_zero] at e
  exact ⟨U, p, hp, e⟩

theorem heart : Heart (i ⋙ F) where
  short := L.short
  inject := L.faithful
  full := L.full_up
  neg := L.neg
  pos := L.pos
  generates P s a Y := by
    obtain ⟨X, ⟨e⟩⟩ := L.essSurj.mem_essImage Y
    exact s.via_iso e (L.generates _ (s.comap L.exact) a X)

end Localization

end OAI.NumberTheory.Langlands.Derived
