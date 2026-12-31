module

public import OAI.NumberTheory.Langlands.BlochKato.Section.External

/-!
# Coefficient join through a small family

At disjoint external support, intersection with an external coefficient
preserves the relevant binary joins.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.External

open ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] [MulAction Sym E]
variable (e : External F E)

lemma inf_inc_sup {u} (hu : F.Small u) {x y : E}
    (hx : Apart u x) (hy : Apart u y) (hs : Apart u (x ⊔ y)) (hi : Apart u (x ⊓ y)) :
    u ⊓ e.inc (x ⊔ y) = u ⊓ e.inc x ⊔ (u ⊓ e.inc y) := by
  have h : u ⊓ e.inc x ⊔ (u ⊓ e.inc y) ≤ u ⊓ e.inc (x ⊔ y) :=
    by rw [map_sup]; exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
  refine le_antisymm (F.reflect fun w => ?_) h
  let g := F.ell w
  have mod (a b : F) : g (a ⊔ b) ⊥ + g (a ⊓ b) ⊥ = g a ⊥ + g b ⊥ := by
    rw [← g.add le_sup_right bot_le, g.sup, g.split a (bot_le (a := b))]
    ac_rfl
  have he : g (u ⊓ e.inc x ⊔ (u ⊓ e.inc y)) ⊥ = g (u ⊓ e.inc (x ⊔ y)) ⊥ := by
    have hfin : g ((u ⊓ e.inc x) ⊓ (u ⊓ e.inc y)) ⊥ ≠ ⊤ :=
      ((hu.mono (inf_le_left.trans inf_le_left)).finite w ⊥).ne
    apply (ENNReal.add_left_inj hfin).mp
    rw [mod, show (u ⊓ e.inc x) ⊓ (u ⊓ e.inc y) = u ⊓ e.inc (x ⊓ y) by
      rw [map_inf, inf_assoc, inf_left_comm (e.inc x), ← inf_assoc, inf_idem]]
    dsimp [g]
    rw [e.length w hu hx, e.length w hu hy, e.length w hu hs, e.length w hu hi,
      ← add_mul, ← add_mul, ← ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _),
      ← ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), rk_sup_add_rk_inf]
  apply (ENNReal.add_left_inj ((hu.mono (h.trans inf_le_left)).finite w ⊥).ne).mp
  rw [g.add h bot_le, zero_add, he]

end OAI.NumberTheory.Langlands.BlochKato.Section.External
