module

public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Switching along an idempotent

We use the elementary operation of taking two short exact sequences
with the same objects, both commuting with idempotents, and using
the first action or the second according to the idempotent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Spin
open ShaFiniteness Stage Obj

variable {C : Stage} {X Y Z : C.Obj}

def switch (p : X ⟶ₒ X) (a b : X ⟶ₒ Y) : X ⟶ₒ Y :=
  a ∘ₒ p + b ∘ₒ (X.id - p)

theorem switch_apply (p : X ⟶ₒ X) (a b : X ⟶ₒ Y) (x : X) :
    switch p a b x = a (p x) + b (x - p x) := rfl

theorem switch_id (a b : X ⟶ₒ Y) : switch X.id a b = a :=
  Hom.ext fun x => by simp [switch_apply]

theorem switch_zero (a b : X ⟶ₒ Y) : switch 0 a b = b :=
  Hom.ext fun x => by simp [switch_apply]

theorem switch_both (p : X ⟶ₒ X) (a : X ⟶ₒ Y) : switch p a a = a :=
  Hom.ext fun x => by simp [switch_apply]

theorem switch_post (p : X ⟶ₒ X) (a b : X ⟶ₒ Y) (f : Y ⟶ₒ Z) :
    f ∘ₒ switch p a b = switch p (f ∘ₒ a) (f ∘ₒ b) :=
  Hom.ext fun x => by simp [switch_apply]

theorem switch_sq {Z' : C.Obj} {p : X ⟶ₒ X} {q : Z ⟶ₒ Z} {a b : X ⟶ₒ Y} {c d : Z ⟶ₒ Z'}
    {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z'} (hp : Sq f f p q)
    (ha : Sq f g a c) (hb : Sq f g b d) :
    Sq f g (switch p a b) (switch q c d) := by
  apply Sq.of_apply
  intro x
  rw [switch_apply, switch_apply, map_add, ha.w_apply, hb.w_apply, map_sub, hp.w_apply]

theorem switch_add (p : X ⟶ₒ X) (a b c d : X ⟶ₒ Y) :
    switch p (a + c) (b + d) = switch p a b + switch p c d :=
  Hom.ext fun x => by simp only [switch_apply, Hom.add_apply]; rw [add_add_add_comm]

theorem switch_map {D : Stage} (F : AddFun C D) (p : X ⟶ₒ X) (a b : X ⟶ₒ Y) :
    F.map (switch p a b) = switch (F.map p) (F.map a) (F.map b) := by
  have H : F.map (X.id - p) = F.map X.id - F.map p :=
    eq_sub_of_add_eq (by rw [← F.map_add, sub_add_cancel])
  rw [switch, F.map_add, F.map_comp, F.map_comp, H, F.map_id]; rfl

section projection
variable {p : X ⟶ₒ X} {q : Y ⟶ₒ Y} {r : Z ⟶ₒ Z} {a b : X ⟶ₒ Y} {c d : Y ⟶ₒ Z}

private theorem projections (hp : p ∘ₒ p = p)
    (ha : Sq p q a a) (hb : Sq p q b b) (x : X) :
    q (switch p a b x) = a (p x) ∧
      switch p a b x - q (switch p a b x) = b (x - p x) := by
  have h : p (p x) = p x := DFunLike.congr_fun hp x
  rw [switch_apply, map_add, ha.w_apply, hb.w_apply, map_sub p, h, sub_self, map_zero]
  simp

private theorem assemble (hp : p ∘ₒ p = p)
    (ha : Sq p q a a) (hb : Sq p q b b) (x x' : X) :
    switch p a b (p x + (x' - p x')) = q (a x) + (b x' - q (b x')) := by
  have h (z : X) : p (p z) = p z := DFunLike.congr_fun hp z
  rw [switch_apply, map_add p, map_sub p, h, h, sub_self, add_zero, add_sub_cancel_left,
    ha.w_apply, hb.w_apply, map_sub]

theorem switch_comp (hp : p ∘ₒ p = p)
    (ha : Sq p q a a) (hb : Sq p q b b) (c d : Y ⟶ₒ Z) :
    switch q c d ∘ₒ switch p a b = switch p (c ∘ₒ a) (d ∘ₒ b) := by
  refine Hom.ext fun x => ?_
  have ⟨h₁, h₂⟩ := projections hp ha hb x
  rw [Hom.comp_apply, switch_apply, h₂, h₁]; rfl

theorem switch_short (hp : p ∘ₒ p = p) (hq : q ∘ₒ q = q)
    (ha : Sq p q a a) (hb : Sq p q b b)
    (hc : Sq q r c c) (hd : Sq q r d d)
    (h : a.Short c) (k : b.Short d) :
    (switch p a b).Short (switch q c d) := by
  refine ⟨?_, Hom.exact_iff.mpr (fun y => ⟨?_, ?_⟩), ?_⟩
  · intro x y e
    have ⟨hx, hx'⟩ := projections hp ha hb x
    have ⟨hy, hy'⟩ := projections hp ha hb y
    have h₁ := h.injective (show a (p x) = a (p y) by rw [← hx, ← hy, e])
    have h₂ := k.injective (show b (x - p x) = b (y - p y) by rw [← hx', ← hy', e])
    simpa [h₁] using h₂
  · rintro ⟨x, rfl⟩
    rw [← Hom.comp_apply, switch_comp hp ha hb,
      h.exact.comp_zero, k.exact.comp_zero, switch_both]; rfl
  · intro e
    have ⟨hc', hd'⟩ := projections hq hc hd y
    rw [e, map_zero] at hc' hd'
    obtain ⟨x, hx⟩ := h.exact.exists_eq hc'.symm
    obtain ⟨x', hx'⟩ := k.exact.exists_eq ((sub_self _).symm.trans hd').symm
    refine ⟨p x + (x' - p x'), ?_⟩
    rw [assemble hp ha hb, hx, hx', map_sub]
    have : q (q y) = q y := DFunLike.congr_fun hq y
    rw [this, sub_self, sub_zero, add_sub_cancel]
  · intro z
    obtain ⟨y, hy⟩ := h.surjective z
    obtain ⟨y', hy'⟩ := k.surjective z
    refine ⟨q y + (y' - q y'), ?_⟩
    rw [assemble hq hc hd, hy, hy', add_sub_cancel]

end projection

end OAI.NumberTheory.BSD.Spin
