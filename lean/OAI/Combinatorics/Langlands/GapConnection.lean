module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Gap connections

Ranked lattice analogue of a Galois connection, using the value (not only vanishing)
of the gap. As for pushing/pulling along an arrow in a length category.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

variable {α β γ : Type*} [Lattice α] [Ranked α] [Lattice β] [Ranked β] [Lattice γ] [Ranked γ]

/-- Gap adjunction. -/
def GapConnection (l : α → β) (u : β → α) : Prop :=
  ∀ x y, gap (l x) y = gap x (u y)

namespace GapConnection
variable {l : α → β} {u : β → α}

lemma id : GapConnection (α := α) id id := fun _ _ => rfl

variable (gc : GapConnection l u)
include gc

lemma compose {m : β → γ} {v : γ → β} (h : GapConnection m v) :
    GapConnection (m ∘ l) (u ∘ v) :=
  fun _ _ => (h _ _).trans (gc ..)

lemma galois : GaloisConnection l u := fun _ _ => by rw [← gap_eq_zero, gc, gap_eq_zero]

lemma gap_l_le (x y : α) : gap (l x) (l y) ≤ gap x y := by
  rw [gc]
  exact gap_anti_right (gc.galois.le_u_l _) _

lemma gap_u_le (x y : β) : gap (u x) (u y) ≤ gap x y := by
  rw [← gc]
  exact gap_mono_left (gc.galois.l_u_le _) _

lemma rdist_l_le (x y : α) : rdist (l x) (l y) ≤ rdist x y :=
  add_le_add (gc.gap_l_le ..) (gc.gap_l_le ..)

lemma rdist_u_le (x y : β) : rdist (u x) (u y) ≤ rdist x y :=
  add_le_add (gc.gap_u_le ..) (gc.gap_u_le ..)

omit gc in private lemma diff_inf (a b c : α) :
    gap (a ⊓ b) c = gap a (b ⊓ c) - gap a b := by
  rw [gap, gap, gap, inf_assoc, sub_sub_sub_cancel_left]

omit gc in private lemma diff_sup (a b c : α) :
    gap c (a ⊔ b) = gap (c ⊔ a) b - gap a b := by
  rw [gap_eq, gap_eq, gap_eq, sup_assoc, sub_sub_sub_cancel_right]

lemma l_inf_u (x : α) (y : β) : l (x ⊓ u y) = l x ⊓ y := by
  have h (z : β) : gap (l (x ⊓ u y)) z = gap (l x ⊓ y) z := by
    rw [gc, diff_inf, ← gc.galois.u_inf, ← gc, ← gc, diff_inf]
  exact le_antisymm (gap_eq_zero.mp ((h _).trans (gap_self _)))
    (gap_eq_zero.mp ((h _).symm.trans (gap_self _)))

lemma u_l_sup (x : α) (y : β) : u (l x ⊔ y) = x ⊔ u y := by
  have h (z : α) : gap z (u (l x ⊔ y)) = gap z (x ⊔ u y) := by
    rw [← gc, diff_sup, ← gc.galois.l_sup, gc, gc, diff_sup]
  exact le_antisymm (gap_eq_zero.mp ((h _).symm.trans (gap_self _)))
    (gap_eq_zero.mp ((h _).trans (gap_self _)))

lemma exchange (x : α) (y : β) :
    rk (l x ⊔ y) + rk (x ⊓ u y) = rk x + rk y :=
  sub_eq_sub_iff_add_eq_add.mp ((gap_eq ..).symm.trans (gc ..))

lemma u_l [OrderBot β] (x : α) : u (l x) = x ⊔ u ⊥ := by
  rw [← gc.u_l_sup, sup_bot_eq]

lemma l_u [OrderTop α] (y : β) : l (u y) = l ⊤ ⊓ y := by
  rw [← gc.l_inf_u, top_inf_eq]

section Epic

variable [OrderTop α] [OrderTop β]

lemma l_u_eq (h : l ⊤ = ⊤) (y : β) : l (u y) = y := by rw [gc.l_u, h, top_inf_eq]

lemma u_sup (h : l ⊤ = ⊤) (x y : β) : u (x ⊔ y) = u x ⊔ u y := by
  rw [← gc.u_l_sup, gc.l_u_eq h]

lemma gap_u (h : l ⊤ = ⊤) (x y : β) : gap (u x) (u y) = gap x y := by
  rw [← gc, gc.l_u_eq h]

lemma rdist_u (h : l ⊤ = ⊤) (x y : β) : rdist (u x) (u y) = rdist x y :=
  congrArg₂ (· + ·) (gc.gap_u h ..) (gc.gap_u h ..)

lemma rk_u (h : l ⊤ = ⊤) (x : β) : rk (u x) = rk x + (rk (⊤ : α) - rk (⊤ : β)) := by
  rw [add_comm, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm]
  simpa only [top_inf_eq, h, top_sup_eq] using gc.exchange ⊤ x

end Epic

section Monic

variable [OrderBot α] [OrderBot β]

lemma u_l_eq (h : u ⊥ = ⊥) (x : α) : u (l x) = x := by rw [gc.u_l, h, sup_bot_eq]

lemma l_inf (h : u ⊥ = ⊥) (x y : α) : l (x ⊓ y) = l x ⊓ l y := by
  rw [← gc.l_inf_u, gc.u_l_eq h]

lemma gap_l (h : u ⊥ = ⊥) (x y : α) : gap (l x) (l y) = gap x y := by
  rw [gc, gc.u_l_eq h]

lemma rdist_l (h : u ⊥ = ⊥) (x y : α) : rdist (l x) (l y) = rdist x y :=
  congrArg₂ (· + ·) (gc.gap_l h ..) (gc.gap_l h ..)

lemma rk_l (h : u ⊥ = ⊥) (x : α) : rk (l x) = rk x + (rk (⊥ : β) - rk (⊥ : α)) := by
  rw [← add_sub_assoc, eq_sub_iff_add_eq]
  simpa only [sup_bot_eq, h, inf_bot_eq] using gc.exchange x ⊥

end Monic

end GapConnection

end OAI.Combinatorics.Langlands
