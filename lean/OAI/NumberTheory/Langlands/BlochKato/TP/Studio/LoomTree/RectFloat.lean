module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# On an unmarked tree, any unary twist is floating
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
  {T : Finset ℕ} {K : Set (Twist P S)}

theorem LoomTree.floating_unary (h : LoomTree a T K) (hl : F.Loom t a)
    {d : Twist P S} (flat : d.2 = 0) : F.Floating K d := by
  suffices main : ∀ r, F.Floating K (rect r) by
    have : d = rect d.1 := Prod.ext rfl flat
    rw [this]
    apply main
  intro r
  induction r using Finsupp.induction with
  | zero => rw [map_zero]; exact .zero
  | single_add i p _ _ _ ih =>
    rw [map_add, rect_single]
    have m := h.monic_mark hl i (le_sup_right : 0 ≤ p ⊔ 0)
    exact (m.floating.mono (mark_le_mark.mpr le_sup_left)).add ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
