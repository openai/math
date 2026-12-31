module

public import OAI.NumberTheory.Langlands.Derived.Eff
import OAI.NumberTheory.Langlands.Derived.Cells

/-! The embedded heart is closed under extensions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {D : TriCat.{0}}

namespace Heart

variable [Abel A] {j : A ⥤ D} (h : Heart j)
include h

private lemma cone {Y : D} {U V}
    (o : Orth j (D.shift Y (-1))) (e : D.ext (j.obj U) (j.obj V) Y) :
    ∃ W, Nonempty (j.obj W ≅ Y) := by
  obtain ⟨a, b, t⟩ := e
  obtain ⟨f, rfl⟩ := h.full a
  obtain ⟨_, r⟩ := t.rot' (D.shift_neg_one Y)
  have m : f.Monic := by
    apply Mor.monic_of_cancel
    intro X u v eu
    exact h.inject (r.lift_ext (o X) (by rw [← arr_seq, ← arr_seq, eu]))
  obtain ⟨W, _, s⟩ := coker m
  obtain ⟨e, _⟩ := (h.short s).cone_iso t
  exact ⟨W, ⟨e⟩⟩

variable [j.Additive]

omit h [Abel A] in
private lemma sum {Y : D} {X U} (a : j.obj X ⟶ Y) (b : j.obj U ⟶ Y) :
    ∃ c : j.obj (bip X U) ⟶ Y, arr j bip.inl ≫ c = a ∧ arr j bip.inr ≫ c = b := by
  refine ⟨(arr j bip.fst ≫ a) + (arr j bip.snd ≫ b), ?_, ?_⟩ <;>
    simp [Preadditive.comp_add, ← Category.assoc, ← arr_seq, arr_zero, arr_id]

theorem closed {Y : D} {X Z} (e : D.ext (j.obj X) Y (j.obj Z)) :
    ∃ W, Nonempty (j.obj W ≅ Y) := by
  have o := Orth.ext (e.shift (-1)) (h.neg X (by decide)) (h.neg Z (by decide))
  obtain ⟨a, g, t⟩ := e
  obtain ⟨d, r⟩ := t.rot (D.shift_one (j.obj X))
  obtain ⟨U, p, hp, hd⟩ := h.pos X one_pos Z d
  obtain ⟨b, hb⟩ := r.lift hd
  obtain ⟨c, left, right⟩ := sum a b
  obtain ⟨T, w, tc⟩ := D.cone c
  rw [← left] at t
  have s := h.short (shortA_iff.mpr (bip.short_inl X U))
  obtain ⟨z, v, tz, hz, _⟩ := s.oct tc t
  have z' : arr j p = z := by
    rw [← hb, ← right, Category.assoc, hz, ← Category.assoc, ← arr_seq]
    simp [arr_id]
  subst z
  obtain ⟨K, u, k⟩ := ker hp
  obtain ⟨_, s⟩ := tc.rot' ((h.short k).susp tz)
  exact h.cone o s.ext

end Heart

end OAI.NumberTheory.Langlands.Derived
