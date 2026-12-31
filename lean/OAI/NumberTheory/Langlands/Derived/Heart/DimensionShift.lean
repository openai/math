module

public import OAI.NumberTheory.Langlands.Derived.Sync.Devissage
public import OAI.NumberTheory.Langlands.Derived.Eff
import OAI.NumberTheory.Langlands.Derived.Cells

/-! Dimension shifting the full faithfulness criterion. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

namespace Heart

variable [Abel A] {i : A ⥤ C} {F : C ⥤ D} [F.Additive]
    (h : Heart i) (s : Sync F)
include h s

private lemma step {Y W : C} (t : C.susp Y W)
    (ih : ∀ X, BijHom F (i.obj X) Y)
    (src : Eff i W) (tgt : Eff (i ⋙ F) (F.obj W)) (X) :
    BijHom F (i.obj X) W := by
  constructor
  · intro a b hab
    obtain ⟨U, p, hp, e⟩ := src X (a-b)
    obtain ⟨K, u, k⟩ := ker hp
    obtain ⟨_, r⟩ := (h.short k).rot (C.shift_one (i.obj K))
    exact sub_eq_zero.mp (clear_five s.exact r (C.shift_one (i.obj U))
      ((s.bij (C.shift_one _) t).mp (ih K))
      ((s.bij (C.shift_one _) t).mp (ih U)) e (by rw [F.map_sub, hab, sub_self]))
  · intro a
    obtain ⟨U, p, hp, e⟩ := tgt X a
    obtain ⟨K, u, k⟩ := ker hp
    obtain ⟨_, r⟩ := (h.short k).rot (C.shift_one (i.obj K))
    exact lift_five s.exact r ((s.bij (C.shift_one _) t).mp (ih K)) e

theorem ff
    (A0 : StrictFF (i ⋙ F))
    (neg : ∀ Y n, n < 0 → Orth (i ⋙ F) (D.shift (F.obj (i.obj Y)) n))
    (pos : ∀ Y n, 0 < n → Eff (i ⋙ F) (D.shift (F.obj (i.obj Y)) n)) :
    F.Full ∧ F.Faithful := by
  apply s.devissage h.generates
  intro X Y n
  revert X
  refine Int.inductionOn' (motive := fun n => ∀ X, BijHom F (i.obj X) (C.shift (i.obj Y) n))
    n 0 ?_ ?_ ?_
  · rw [C.shift_zero]
    intro X
    constructor
    · intro a b e
      obtain ⟨a, rfl⟩ := h.full a
      obtain ⟨b, rfl⟩ := h.full b
      exact congrArg (arr i) (A0.inject e)
    · intro f
      obtain ⟨a, ha⟩ := A0.full (X := X) (Y := Y) f
      exact ⟨_, ha⟩
  · intro n hn ih
    have hn' : 0 < n + 1 := by omega
    exact step h s (C.susp_shift _ n) ih (h.pos _ hn')
      ((pos Y _ hn').iso (s.exact.shift ..).some.symm)
  · intro n hn _ X
    have hn' : n - 1 < 0 := by omega
    constructor
    · intro a b _
      exact (h.neg Y hn' X a).trans (h.neg Y hn' X b).symm
    · intro a
      refine ⟨0, (cancel_mono (s.exact.shift (i.obj Y) (n-1)).some.hom).mp ?_⟩
      rw [F.map_zero, zero_comp]
      exact (neg Y _ hn' X _).symm

end Heart

end OAI.NumberTheory.Langlands.Derived
